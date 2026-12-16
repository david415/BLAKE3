//! Compile against the retained library, with no Cargo rebuild.
use blake3_servil_core::{Mode, throughput::TreeHasher};

fn main() {
    blake3_servil_core::initialize();
    let input: [u8; 1024] = core::array::from_fn(|i| (i % 251) as u8);
    let tree = TreeHasher::new(Mode::Plain);
    let pinned = TreeHasher::new(Mode::Plain).on_this_core();
    // The two endpoints in test_vectors/test_vectors.json.
    const EMPTY: &str = "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262";
    const FULL: &str = "42214739f095a406f3fc83deb889744ac00df831c10daa55189b5d121c855af7";
    for (n, expected) in [(0, EMPTY), (1024, FULL)] {
        let hash = tree.hash(&input[..n]);
        assert_eq!(hash.to_hex().as_str(), expected);
        assert_eq!(hash.as_bytes(), pinned.hash(&input[..n]).as_bytes());
        println!("{n} bytes: {expected}");
    }
}
