#!/usr/bin/env python3
"""Generate c/blake3_chunk_root_x86-64_unix.S: the root hash of an input of
one chunk or less, in one call that touches no stack memory.

    python3 tools/gen_x86_chunk_root.py > c/blake3_chunk_root_x86-64_unix.S

Why: a caller that writes a short message and hashes it at once has its
stores still in flight when the hash runs. A load of ours whose address
shares the message's low 12 bits is held behind them (4 KiB aliasing): on
an AMD EPYC 9255, hash() of 64 bytes ran at 1.05 or 1.45-1.55 ns/B by where
its stack frames fell (bench-hashes #65). The chunk path through ChunkState
copies the message to the stack and keeps the chaining value there; this
kernel keeps both in registers, as AArch64's c1 kernel already does (flat at
every offset on the M4 Max's VM, #65).

Contracts (System V AMD64; Linux and macOS):

1. `blake3_servil_{sse41,avx2,avx512}_chunk_root(input, key, last, packed, out)`
   - input: `whole` blocks of 64 bytes, read in place (whole = 0..15).
   - key: eight little-endian u32 words.
   - last: the final block, 64 readable bytes (in place when the input ends
     with a whole block; a zero-padded copy otherwise, or zeros when empty).
   - packed: flags | last_len << 8 | whole << 16, last_len 0..64.
   - out: 32 bytes, written once: the root output's first 32 bytes.

2. `blake3_servil_{sse41,avx2,avx512}_root32(input32, key, _unused, flags, out)`
   - input32 (rdi): exactly 32 readable bytes (m[8..15] implicitly zero in registers).
   - key (rsi): eight little-endian u32 words.
   - _unused (rdx): unused (keeps `out` in r8, matching `chunk_root`).
   - flags (rcx): domain flags byte (low 8 bits of rcx).
   - out (r8): 32 bytes, written once: the root output's first 32 bytes (len = 32,
     counter = 0, CHUNK_START | CHUNK_END | ROOT | flags).

Only the arguments' memory is read or written: no push, no spill, no stack
scratch, no constant loads (IV and shuffle masks are built from immediates).
Clobbers rax, rcx, rdx, rdi, r9-r11, xmm0-xmm15 and flags, all caller-saved.
- sse41 needs SSE4.1.
- avx2 needs AVX2 (true 3-operand VEX on xmm; zero vmovdqa permute/rotate copies).
- avx512 needs AVX-512F and AVX-512VL (vprord on xmm + true 3-operand VEX/EVEX).

All entry points are proved bit-exact against BLAKE3's specification by
`tools/verify/prove_x86.py` (Z3).
"""
import sys

CHUNK_START, CHUNK_END, ROOT = 1, 2, 8
IV = (0xBB67AE856A09E667, 0xA54FF53A3C6EF372)
ROT16 = (0x0504070601000302, 0x0D0C0F0E09080B0A)
ROT8 = (0x0407060500030201, 0x0C0F0E0D080B0A09)

# SSE4.1 two-operand stream (kept compact for SSE4.1-only targets).
SSE_ROUND = '''
paddd xmm0 xmm4 | paddd xmm0 xmm1 | pxor xmm3 xmm0 | ror xmm3 16 | paddd xmm2 xmm3 | pxor xmm1 xmm2 | ror xmm1 12
paddd xmm0 xmm5 | paddd xmm0 xmm1 | pxor xmm3 xmm0 | ror xmm3 8 | paddd xmm2 xmm3 | pxor xmm1 xmm2 | ror xmm1 7
pshufd xmm0 xmm0 0x93 | pshufd xmm3 xmm3 0x4E | pshufd xmm2 xmm2 0x39
paddd xmm0 xmm6 | paddd xmm0 xmm1 | pxor xmm3 xmm0 | ror xmm3 16 | paddd xmm2 xmm3 | pxor xmm1 xmm2 | ror xmm1 12
paddd xmm0 xmm7 | paddd xmm0 xmm1 | pxor xmm3 xmm0 | ror xmm3 8 | paddd xmm2 xmm3 | pxor xmm1 xmm2 | ror xmm1 7
pshufd xmm0 xmm0 0x39 | pshufd xmm3 xmm3 0x4E | pshufd xmm2 xmm2 0x93
'''
SSE_PERMUTE = '''
movdqa xmm8 xmm4 | shufps xmm8 xmm5 214 | pshufd xmm9 xmm4 0x0F | pshufd xmm4 xmm8 0x39
movdqa xmm8 xmm6 | shufps xmm8 xmm7 250 | pblendw xmm9 xmm8 0xCC
movdqa xmm8 xmm7 | punpcklqdq xmm8 xmm5 | pblendw xmm8 xmm6 0xC0 | pshufd xmm8 xmm8 0x78
punpckhdq xmm5 xmm7 | punpckldq xmm6 xmm5 | pshufd xmm7 xmm6 0x1E
movdqa xmm5 xmm9 | movdqa xmm6 xmm8
'''
SSE_LOAD = '''
movups xmm4 [{p}] | movups xmm5 [{p}+0x10] | movaps xmm8 xmm4 | shufps xmm4 xmm5 136 | shufps xmm8 xmm5 221 | movaps xmm5 xmm8
movups xmm6 [{p}+0x20] | movups xmm7 [{p}+0x30] | movaps xmm8 xmm6 | shufps xmm6 xmm7 136 | pshufd xmm6 xmm6 0x93
shufps xmm8 xmm7 221 | pshufd xmm7 xmm8 0x93
'''


def stream(text):
    return [i.split() for line in text.strip().splitlines() for i in line.split('|')]


def ror_vex(isa, reg, n):
    if isa == 'avx512':
        return [f'vprord {reg}, {reg}, {n}']
    if n in (16, 8):
        return [f'vpshufb {reg}, {reg}, xmm{15 if n == 16 else 14}']
    return [f'vpslld xmm11, {reg}, {32 - n}', f'vpsrld {reg}, {reg}, {n}', f'vpor {reg}, {reg}, xmm11']


def render_sse(ins):
    op, *args = ins
    if op == 'ror':
        reg, n = args[0], int(args[1])
        if n in (16, 8):
            return [f'pshufb {reg}, xmm{15 if n == 16 else 14}']
        return [f'movdqa xmm11, {reg}', f'pslld {reg}, {32 - n}', f'psrld xmm11, {n}', f'por {reg}, xmm11']
    mem = lambda a: a.replace('[', 'xmmword ptr [')
    return [f'{op} ' + ', '.join(mem(a) for a in args)]


def vex_load(block_ptr):
    """True 3-operand VEX load: 10 instructions, zero wasted vmovaps copies."""
    return [
        f'vmovups xmm8, xmmword ptr [{block_ptr}]',
        f'vmovups xmm9, xmmword ptr [{block_ptr}+0x10]',
        'vshufps xmm4, xmm8, xmm9, 0x88',
        'vshufps xmm5, xmm8, xmm9, 0xdd',
        f'vmovups xmm8, xmmword ptr [{block_ptr}+0x20]',
        f'vmovups xmm9, xmmword ptr [{block_ptr}+0x30]',
        'vshufps xmm6, xmm8, xmm9, 0x88',
        'vshufps xmm7, xmm8, xmm9, 0xdd',
        'vpshufd xmm6, xmm6, 0x93',
        'vpshufd xmm7, xmm7, 0x93',
    ]


def vex_load32(block_ptr):
    """32-byte load: reads only 32 bytes; m[8..15] = 0 in xmm6/xmm7."""
    return [
        f'vmovups xmm8, xmmword ptr [{block_ptr}]',
        f'vmovups xmm9, xmmword ptr [{block_ptr}+0x10]',
        'vshufps xmm4, xmm8, xmm9, 0x88',
        'vshufps xmm5, xmm8, xmm9, 0xdd',
        'vpxor xmm6, xmm6, xmm6',
        'vpxor xmm7, xmm7, xmm7',
    ]


def vex_round(isa, b0, b1, b2, b3, *, first_add_cv_first=False, zero_diag=False, interleave_mid=None, next_b0=None, skip_b0_add=False):
    """One BLAKE3 round in true 3-operand VEX/EVEX with hoisted vpshufd and
    hoisted `xmm0 + b` additions overlapped behind `xmm1`'s rotation latency."""
    out = []
    if not skip_b0_add:
        if first_add_cv_first:
            out += ['vpaddd xmm0, xmm0, xmm1', f'vpaddd xmm0, xmm0, {b0}']
        else:
            out += [f'vpaddd xmm0, xmm0, {b0}', 'vpaddd xmm0, xmm0, xmm1']
    else:
        out += ['vpaddd xmm0, xmm0, xmm1']
    out += [
        'vpxor xmm3, xmm3, xmm0',
        *ror_vex(isa, 'xmm3', 16),
        'vpaddd xmm2, xmm2, xmm3',
        'vpxor xmm1, xmm1, xmm2',
    ]
    if isa == 'avx512':
        # On AVX-512, vprord is 1 instruction; hoist `xmm0 + b1` into its shadow.
        out += [f'vpaddd xmm0, xmm0, {b1}', *ror_vex(isa, 'xmm1', 12)]
    else:
        # On AVX2 (Zen 3), issue vpslld/vpsrld first so the shift port never
        # stalls behind independent ops; overlap `xmm0 + b1` with vpor.
        out += ['vpslld xmm11, xmm1, 20', 'vpsrld xmm1, xmm1, 12', f'vpaddd xmm0, xmm0, {b1}', 'vpor xmm1, xmm1, xmm11']
    if interleave_mid:
        out += interleave_mid
    out += [
        'vpaddd xmm0, xmm0, xmm1',
        'vpxor xmm3, xmm3, xmm0',
        *ror_vex(isa, 'xmm3', 8),
        'vpaddd xmm2, xmm2, xmm3',
        'vpxor xmm1, xmm1, xmm2',
    ]
    if isa == 'avx512':
        out += [
            'vpshufd xmm0, xmm0, 0x93',
            'vpshufd xmm3, xmm3, 0x4e',
            'vpshufd xmm2, xmm2, 0x39',
        ]
        if not zero_diag:
            out.append(f'vpaddd xmm0, xmm0, {b2}')
        out += [*ror_vex(isa, 'xmm1', 7)]
    else:
        out += [
            'vpslld xmm11, xmm1, 25',
            'vpsrld xmm1, xmm1, 7',
            'vpshufd xmm0, xmm0, 0x93',
            'vpshufd xmm3, xmm3, 0x4e',
            'vpshufd xmm2, xmm2, 0x39',
            'vpor xmm1, xmm1, xmm11',
        ]
        if not zero_diag:
            out.append(f'vpaddd xmm0, xmm0, {b2}')
    out += [
        'vpaddd xmm0, xmm0, xmm1',
        'vpxor xmm3, xmm3, xmm0',
        *ror_vex(isa, 'xmm3', 16),
        'vpaddd xmm2, xmm2, xmm3',
        'vpxor xmm1, xmm1, xmm2',
    ]
    if isa == 'avx512':
        if not zero_diag:
            out.append(f'vpaddd xmm0, xmm0, {b3}')
        out += [*ror_vex(isa, 'xmm1', 12)]
    else:
        out += ['vpslld xmm11, xmm1, 20', 'vpsrld xmm1, xmm1, 12']
        if not zero_diag:
            out.append(f'vpaddd xmm0, xmm0, {b3}')
        out.append('vpor xmm1, xmm1, xmm11')
    out += [
        'vpaddd xmm0, xmm0, xmm1',
        'vpxor xmm3, xmm3, xmm0',
        *ror_vex(isa, 'xmm3', 8),
        'vpaddd xmm2, xmm2, xmm3',
        'vpxor xmm1, xmm1, xmm2',
    ]
    if isa == 'avx512':
        out += [
            'vpshufd xmm0, xmm0, 0x39',
            'vpshufd xmm3, xmm3, 0x4e',
            'vpshufd xmm2, xmm2, 0x93',
            *ror_vex(isa, 'xmm1', 7),
        ]
    else:
        out += [
            'vpslld xmm11, xmm1, 25',
            'vpsrld xmm1, xmm1, 7',
            'vpshufd xmm0, xmm0, 0x39',
            'vpshufd xmm3, xmm3, 0x4e',
            'vpshufd xmm2, xmm2, 0x93',
            'vpor xmm1, xmm1, xmm11',
        ]
    return out


def vex_permute(b0, b1, b2, b3, t0, t1):
    """True 3-operand VEX permute with ping-pong register renaming (zero vmovdqa).
    Returns (instructions, (new_b0, new_b1, new_b2, new_b3), (new_t0, new_t1))."""
    ins = [
        f'vshufps {t0}, {b0}, {b1}, 214',
        f'vpshufd {t1}, {b0}, 0x0f',
        f'vpshufd {b0}, {t0}, 0x39',
        f'vshufps {t0}, {b2}, {b3}, 250',
        f'vpblendw {t1}, {t1}, {t0}, 0xcc',
        f'vpunpcklqdq {t0}, {b3}, {b1}',
        f'vpblendw {t0}, {t0}, {b2}, 0xc0',
        f'vpshufd {t0}, {t0}, 0x78',
        f'vpunpckhdq {b1}, {b1}, {b3}',
        f'vpunpckldq {b2}, {b2}, {b1}',
        f'vpshufd {b3}, {b2}, 0x1e',
    ]
    return ins, (b0, t1, t0, b3), (b1, b2)


def body_rolled(isa, block_ptr, *, load32=False):
    """Compact rolled 7-round block compression (for prefix blocks & SSE4.1)."""
    out = []
    if isa == 'sse41':
        if load32:
            out += [
                f'movups xmm4, xmmword ptr [{block_ptr}]',
                f'movups xmm5, xmmword ptr [{block_ptr}+0x10]',
                'movaps xmm8, xmm4',
                'shufps xmm4, xmm5, 136',
                'shufps xmm8, xmm5, 221',
                'movaps xmm5, xmm8',
                'pxor xmm6, xmm6',
                'pxor xmm7, xmm7',
            ]
        else:
            for ins in stream(SSE_LOAD.format(p=block_ptr)):
                out += render_sse(ins)
        out += ['mov al, 7', '9:']
        for ins in stream(SSE_ROUND):
            out += render_sse(ins)
        out += ['dec al', 'jz 8f']
        for ins in stream(SSE_PERMUTE):
            out += render_sse(ins)
        out += ['jmp 9b', '8:', 'pxor xmm0, xmm2', 'pxor xmm1, xmm3']
        return out

    out += vex_load32(block_ptr) if load32 else vex_load(block_ptr)
    out += ['mov al, 7', '9:']
    out += vex_round(isa, 'xmm4', 'xmm5', 'xmm6', 'xmm7')
    out += ['dec al', 'jz 8f']
    perm, (nb0, nb1, nb2, nb3), _ = vex_permute('xmm4', 'xmm5', 'xmm6', 'xmm7', 'xmm8', 'xmm9')
    out += perm
    assert nb0 == 'xmm4' and nb3 == 'xmm7'
    out += [f'vmovdqa xmm5, {nb1}', f'vmovdqa xmm6, {nb2}', 'jmp 9b', '8:']
    out += ['vpxor xmm0, xmm0, xmm2', 'vpxor xmm1, xmm1, xmm3']
    return out


def body_unrolled_from_preloaded(isa, block_ptr, *, load32=False):
    """Unrolled 7-round VEX/EVEX compression assuming the caller already issued:
      vmovups xmm12, [block_ptr]
      vmovups xmm13, [block_ptr+0x10]
    Uses xmm4..xmm9 with ping-pong register renaming (zero vmovdqa copies)."""
    assert isa in ('avx2', 'avx512')
    out = [
        'vshufps xmm4, xmm12, xmm13, 0x88',
        'vshufps xmm5, xmm12, xmm13, 0xdd',
    ]
    if load32:
        mid_load = ['vpxor xmm6, xmm6, xmm6', 'vpxor xmm7, xmm7, xmm7']
    else:
        mid_load = [
            f'vmovups xmm12, xmmword ptr [{block_ptr}+0x20]',
            f'vmovups xmm13, xmmword ptr [{block_ptr}+0x30]',
            'vshufps xmm6, xmm12, xmm13, 0x88',
            'vshufps xmm7, xmm12, xmm13, 0xdd',
            'vpshufd xmm6, xmm6, 0x93',
            'vpshufd xmm7, xmm7, 0x93',
        ]
    b = ('xmm4', 'xmm5', 'xmm6', 'xmm7')
    t = ('xmm8', 'xmm9')
    for r in range(7):
        out += vex_round(
            isa,
            *b,
            first_add_cv_first=(r == 0),
            zero_diag=(load32 and r == 0),
            interleave_mid=(mid_load if r == 0 else None),
        )
        if r < 6:
            perm, b, t = vex_permute(*b, *t)
            out += perm
    out += ['vpxor xmm0, xmm0, xmm2', 'vpxor xmm1, xmm1, xmm3']
    return out


def qword_pair(isa, reg, pair, tmp='rax'):
    """reg = the 16 bytes (low qword, high qword), from immediates."""
    lo, hi = pair
    if isa in ('avx2', 'avx512'):
        return [f'mov {tmp}, {lo:#018x}', f'vmovq {reg}, {tmp}', f'mov {tmp}, {hi:#018x}', f'vpinsrq {reg}, {reg}, {tmp}, 1']
    return [f'mov {tmp}, {lo:#018x}', f'movq {reg}, {tmp}', f'mov {tmp}, {hi:#018x}', f'pinsrq {reg}, {tmp}, 1']


def row3(isa):
    """xmm3 = (counter 0, 0, block_len, flags) from rax = len | flags << 32."""
    if isa in ('avx2', 'avx512'):
        return ['vmovq xmm9, rax', 'vpxor xmm3, xmm3, xmm3', 'vpunpcklqdq xmm3, xmm3, xmm9']
    return ['movq xmm9, rax', 'pxor xmm3, xmm3', 'punpcklqdq xmm3, xmm9']


def kernel_chunk_root(isa):
    name = f'blake3_servil_{isa}_chunk_root'
    if isa == 'sse41':
        out = ['.p2align 6', f'{name}:', f'_{name}:', '_CET_ENDBR']
        out += ['movzx r11d, cl', 'mov r10, rcx', 'shr r10, 8', 'and r10d, 0xff', 'mov r9, rcx', 'shr r9, 16', 'and r9d, 0xff']
        out += ['movups xmm0, xmmword ptr [rsi]', 'movups xmm1, xmmword ptr [rsi+0x10]']
        out += qword_pair(isa, 'xmm15', ROT16, 'rax') + qword_pair(isa, 'xmm14', ROT8, 'rcx')
        out += qword_pair(isa, 'xmm10', IV, 'rax')
        out += [f'mov ecx, {CHUNK_START}', 'test r9, r9', 'jz 3f', '2:']
        out += ['movdqa xmm2, xmm10', 'mov eax, r11d', 'or eax, ecx', 'shl rax, 32', 'or rax, 64'] + row3(isa)
        out += body_rolled(isa, 'rdi')
        out += ['add rdi, 64', 'xor ecx, ecx', 'dec r9', 'jnz 2b', '3:']
        out += ['movdqa xmm2, xmm10', 'mov eax, r11d', 'or eax, ecx', f'or eax, {CHUNK_END | ROOT}', 'shl rax, 32', 'or rax, r10'] + row3(isa)
        out += body_rolled(isa, 'rdx')
        out += ['movups xmmword ptr [r8], xmm0', 'movups xmmword ptr [r8+0x10], xmm1', 'ret']
        return out

    # AVX2 & AVX-512: fall-through zero-branch fast path for `whole == 0` (0..=64 B)!
    # Issue key + first-half message loads at cycle 0 so IV/row3 setup hides completely
    # behind the 4-cycle L1D load latency.
    out = ['.p2align 6', f'{name}:', f'_{name}:', '_CET_ENDBR']
    out += [
        'vmovups xmm0, xmmword ptr [rsi]',
        'vmovups xmm1, xmmword ptr [rsi+0x10]',
        'mov r9, rcx',
        'shr r9, 16',
        'and r9d, 0xff',
        'jnz 2f',
        'vmovups xmm12, xmmword ptr [rdx]',
        'vmovups xmm13, xmmword ptr [rdx+0x10]',
        'movzx eax, cl',
        f'or eax, {CHUNK_START | CHUNK_END | ROOT}',
        'shl rax, 32',
        'mov r10, rcx',
        'shr r10, 8',
        'and r10d, 0xff',
        'or rax, r10',
        *row3(isa),
        *qword_pair(isa, 'xmm2', IV, 'r11'),
    ]
    if isa == 'avx2':
        out += qword_pair(isa, 'xmm15', ROT16, 'rax') + qword_pair(isa, 'xmm14', ROT8, 'r10')
    out += body_unrolled_from_preloaded(isa, 'rdx', load32=False)
    out += [f'jmp .L_{isa}_done']

    out += ['.p2align 4', '2:']
    out += ['movzx r11d, cl', 'mov r10, rcx', 'shr r10, 8', 'and r10d, 0xff']
    if isa == 'avx2':
        out += qword_pair(isa, 'xmm15', ROT16, 'rax') + qword_pair(isa, 'xmm14', ROT8, 'rcx')
    out += qword_pair(isa, 'xmm10', IV, 'rax')
    out += [f'mov ecx, {CHUNK_START}', '4:']
    out += ['vmovdqa xmm2, xmm10', 'mov eax, r11d', 'or eax, ecx', 'shl rax, 32', 'or rax, 64'] + row3(isa)
    out += body_rolled(isa, 'rdi')
    out += ['add rdi, 64', 'xor ecx, ecx', 'dec r9', 'jnz 4b']
    out += ['vmovups xmm12, xmmword ptr [rdx]', 'vmovups xmm13, xmmword ptr [rdx+0x10]']
    out += ['vmovdqa xmm2, xmm10', 'mov eax, r11d', f'or eax, {CHUNK_END | ROOT}', 'shl rax, 32', 'or rax, r10'] + row3(isa)
    out += body_unrolled_from_preloaded(isa, 'rdx', load32=False)
    out += [f'.L_{isa}_done:', 'vmovups xmmword ptr [r8], xmm0', 'vmovups xmmword ptr [r8+0x10], xmm1', 'ret']
    return out


def kernel_root32(isa):
    """Zero-stack 32-byte root hash: (input32=rdi, key=rsi, _=rdx, flags=rcx, out=r8)."""
    name = f'blake3_servil_{isa}_root32'
    if isa == 'sse41':
        out = ['.p2align 6', f'{name}:', f'_{name}:', '_CET_ENDBR']
        out += ['movups xmm0, xmmword ptr [rsi]', 'movups xmm1, xmmword ptr [rsi+0x10]']
        out += qword_pair(isa, 'xmm15', ROT16, 'r9') + qword_pair(isa, 'xmm14', ROT8, 'r10')
        out += qword_pair(isa, 'xmm2', IV, 'r11')
        out += ['movzx eax, cl', f'or eax, {CHUNK_START | CHUNK_END | ROOT}', 'shl rax, 32', 'or rax, 32'] + row3(isa)
        out += body_rolled(isa, 'rdi', load32=True)
        out += ['movups xmmword ptr [r8], xmm0', 'movups xmmword ptr [r8+0x10], xmm1', 'ret']
        return out

    out = ['.p2align 6', f'{name}:', f'_{name}:', '_CET_ENDBR']
    out += [
        'vmovups xmm0, xmmword ptr [rsi]',
        'vmovups xmm1, xmmword ptr [rsi+0x10]',
        'vmovups xmm12, xmmword ptr [rdi]',
        'vmovups xmm13, xmmword ptr [rdi+0x10]',
        'movzx eax, cl',
        f'or eax, {CHUNK_START | CHUNK_END | ROOT}',
        'shl rax, 32',
        'or rax, 32',
        *row3(isa),
        *qword_pair(isa, 'xmm2', IV, 'r11'),
    ]
    if isa == 'avx2':
        out += qword_pair(isa, 'xmm15', ROT16, 'r9') + qword_pair(isa, 'xmm14', ROT8, 'r10')
    out += body_unrolled_from_preloaded(isa, 'rdi', load32=True)
    out += ['vmovups xmmword ptr [r8], xmm0', 'vmovups xmmword ptr [r8+0x10], xmm1', 'ret']
    return out


def main():
    print('// Generated by tools/gen_x86_chunk_root.py: edit that, not this.')
    print('#if defined(__ELF__) && defined(__linux__)\n.section .note.GNU-stack,"",%progbits\n#endif')
    print('#if defined(__ELF__) && defined(__CET__) && defined(__has_include)\n#if __has_include(<cet.h>)\n#include <cet.h>\n#endif\n#endif')
    print('#if !defined(_CET_ENDBR)\n#define _CET_ENDBR\n#endif')
    print('.intel_syntax noprefix')
    for isa in ('sse41', 'avx2', 'avx512'):
        print(f'.global blake3_servil_{isa}_chunk_root\n.global _blake3_servil_{isa}_chunk_root')
        print(f'.global blake3_servil_{isa}_root32\n.global _blake3_servil_{isa}_root32')
    print('#ifdef __APPLE__\n.text\n#else\n.section .text\n#endif')
    for isa in ('sse41', 'avx2', 'avx512'):
        for line in kernel_chunk_root(isa):
            print(line if line.endswith(':') or line.startswith('.') or line == '_CET_ENDBR' else f'        {line}')
        for line in kernel_root32(isa):
            print(line if line.endswith(':') or line.startswith('.') or line == '_CET_ENDBR' else f'        {line}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
