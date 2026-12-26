import Publication
import Walk.Steps

/-! The only native compression premise. No assumed root flag, padding,
    message preparation, result serialization or public API operation. -/
open Aeneas Aeneas.Std Result actual_api Checked
namespace OneBlock

def abi (n f : U8) : U64 := word (n.val * 2^24 + f.val)

theorem fields (n f : U8) : (abi n f).val = n.val * 2^24 + f.val := by
  have h : n.val < 256 := n.hBounds
  have g : f.val < 256 := f.hBounds
  exact wval (by rw [UScalarTy.U64_numBits_eq]; omega)

def compressed (cv : CV) (b : Block) (t : U64) (n f : Nat) : CV :=
  rust (Blake3.first8 (Blake3.BLAKE3_COMPRESS (words cv) (Blake3.wordsLE (bytes b.val) 0 16)
    t.val.toUInt64 n.toUInt32 f.toUInt32))

/-- AArch64 C1, count one. x0=x6=b, x1=1, x2=x5=cv in place, x3=t,
    x4 has one base byte, zero start/end bytes, n in byte 3 and zero above.
    All 64 bytes b are inputs; the kernel does not do the zero padding. -/
def C1 (host : Runtime) : Prop :=
  ∀ (cv : CV) (b : Block) (t : U64) (n f : U8), n.val ≤ 64 →
    host.kernel false cv b t (abi n f) = ok (compressed cv b t n.val f.val)

/-- A consistency witness only, not a native implementation. Neither
    prefetch nor the unrolled variant is needed in C1. -/
abbrev exampleHost (p : platform.Platform) : Runtime where
  kernel unrolled cv b t packed :=
    if unrolled then fail .panic else
    ok (compressed cv b t (packed.val / 2^24) (packed.val % 256))
  short _ _ _ _ _ := fail .panic
  startup := Launch.warm (Launch.slot 0#u8 (Launch.tag p))
  prefetch _ _ _ := ok ()

theorem consistent (p : platform.Platform) : C1 (exampleHost p) ∧ @platform.Platform.detect (exampleHost p) = ok p := by
  refine ⟨?_,Launch.published _ 0#u8 p rfl⟩
  intro cv b t n f _
  have g : f.val < 256 := f.hBounds
  have len : (abi n f).val / 2^24 = n.val := by rw [fields]; omega
  have flags : (abi n f).val % 256 = f.val := by rw [fields]; omega
  change ok (compressed cv b t ((abi n f).val / 2^24) ((abi n f).val % 256)) = _
  rw [len, flags]

private theorem join (a b : Nat) (lt : b < 2^24) :
    (a <<< 24 ||| b) = a * 2^24 + b := by
  have q : (a <<< 24 ||| b) / 2^24 = a := by
    rw [Nat.or_div_two_pow,Nat.shiftLeft_eq,Nat.mul_div_cancel _ (by decide : 0 < 2^24),
      Nat.div_eq_of_lt lt,Nat.or_zero]
  have r : (a <<< 24 ||| b) % 2^24 = b := by
    rw [Nat.or_mod_two_pow,Nat.shiftLeft_eq,Nat.mul_mod_left,Nat.mod_eq_of_lt lt,Nat.zero_or]
  have e := Nat.mod_add_div (a <<< 24 ||| b) (2^24)
  rw [q,r,Nat.mul_comm,Nat.add_comm] at e
  exact e.symm

variable [host : Runtime]

/-- Check the actual casts, shift, OR and const-generic choice. -/
theorem packed (u : Bool) (cv : CV) (b : Block) (n : U8) (t : U64) (f : U8) :
    neon_hybrid.compress_in_place_with u cv b n t f = host.kernel u cv b t (abi n f) := by
  have hn : n.val < 256 := n.hBounds
  have hf : f.val < 256 := f.hBounds
  obtain ⟨x,shift,val,v⟩ := succeeds (UScalar.ShiftLeft_spec
    (UScalar.cast .U64 n) 24#u32 _ (by decide) rfl)
  have wrap := wrapShift (UScalar.cast .U64 n) 24#u32 x (by decide) v
  have vx : x.val = n.val <<< 24 := by
    rw [val,UScalar.size,UScalarTy.U64_numBits_eq,UScalar.cast_val_eq,UScalarTy.U64_numBits_eq,
      Nat.mod_eq_of_lt (show n.val < 2^64 by omega),lit,
      Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)]
  have eq : UScalar.cast .U64 f ||| x = abi n f := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_or,UScalar.cast_val_eq,UScalarTy.U64_numBits_eq,Nat.mod_eq_of_lt (by omega),
      vx,fields,Nat.or_comm,join _ _ (by omega)]
  have eitherShift := And.intro shift wrap
  simp only [neon_hybrid.compress_in_place_with,Std.lift,bind_ok,eitherShift,eq,neon_hybrid.call_in_place]

theorem dispatch (p : platform.Platform) (cv : CV) (b : Block) (n : U8) (t : U64) (f : U8)
    (h : n.val ≤ 64) :
    p.compress_in_place cv b n t f = host.kernel false cv b t (abi n f) := by
  have check : core.convert.num.FromUsizeU8.from n ≤ BLOCK_LEN := by
    rw [UScalar.le_equiv,BLOCK_LEN,lit]
    change (UScalar.cast .Usize n).val ≤ 64
    rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt (Walk.small (by omega))]; exact h
  simp only [platform.Platform.compress_in_place,Std.lift,bind_ok,massert,check,
    ↓reduceIte,trace.counted,platform.Platform.compress_in_place_raw,
    neon_hybrid.compress_in_place,packed]
end OneBlock
