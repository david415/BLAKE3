// Small standard-library oracle for Compare.lean. Not a second hash implementation.
fn main() {
    for n in 0..=37 {
        for m in 0..=9 {
            let input: Vec<u8> = (0..n).map(|i| (7 * i + 21) as u8).collect();
            let (chunks, tail) = input.as_chunks::<4>();
            let mut loaded: Vec<u32> = (0..m).map(|i| 0xc0ff_ee00 + 11 * i).collect();
            for (dst, &chunk) in loaded.iter_mut().zip(chunks) {
                *dst = u32::from_le_bytes(chunk);
            }
            let words: Vec<u32> = (0..m).map(|i| 0x8060_4020 + i * 0x0101_0101).collect();
            let mut output = input.clone();
            for (dst, &word) in output.chunks_exact_mut(4).zip(words.iter()) {
                dst.copy_from_slice(&word.to_le_bytes());
            }
            // Also exercise the two root-reconstruction bindings, including
            // trailing_zeros(0) and every possible nonzero trailing count.
            let i = (10 * n + m) as u64;
            let first = if i == 0 { 0 } else { (2 * i + 1) << (i % 64) };
            let pair = [[n as u8; 32], [m as u8 + 100; 32]];
            let (zeros, flat) = (first.trailing_zeros(), pair.as_flattened());
            println!("{n} {m}: {loaded:?} {tail:?} {output:?} {zeros} {flat:?}");
        }
    }
}
