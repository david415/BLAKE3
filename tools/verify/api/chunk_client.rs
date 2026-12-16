//! Compile against the retained library, with no Cargo rebuild.
use blake3_servil_core::{
    Mode,
    convenience::{hash, hash_with},
    throughput::{TreeHasher, context_key},
};

fn main() {
    // The two endpoints in test_vectors/test_vectors.json, first 32 bytes.
    const KEY: &[u8; 32] = b"whats the Elvish word for friend";
    const CONTEXT: &str = "BLAKE3 2019-12-27 16:29:52 test vectors context";
    const EMPTY: &str = "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262";
    const FULL: &str = "42214739f095a406f3fc83deb889744ac00df831c10daa55189b5d121c855af7";
    const EMPTY_KEYED: &str = "92b2b75604ed3c761f9d6f62392c8a9227ad0ea3f09573e783f1498a4ed60d26";
    const FULL_KEYED: &str = "75c46f6f3d9eb4f55ecaaee480db732e6c2105546f1e675003687c31719c7ba4";
    const EMPTY_DERIVED: &str = "2cc39783c223154fea8dfb7c1b1660f2ac2dcbd1c1de8277b0b0dd39b7e50d7d";
    const FULL_DERIVED: &str = "7356cd7720d5b66b6d0697eb3177d9f8d73a4a5c5e968896eb6a689684302706";

    blake3_servil_core::initialize();
    assert_eq!(hash(&[]).to_hex().as_str(), EMPTY);
    blake3_servil_core::initialize(); // the already initialized path
    let input: [u8; 1024] = core::array::from_fn(|i| (i % 251) as u8);
    let prepared = context_key(CONTEXT);
    let tree = TreeHasher::new(Mode::Plain);
    let pinned = TreeHasher::new(Mode::Plain).on_this_core();
    for (n, plain, keyed, derived) in [(0, EMPTY, EMPTY_KEYED, EMPTY_DERIVED), (1024, FULL, FULL_KEYED, FULL_DERIVED)] {
        let msg = &input[..n];
        let answer = hash(msg);
        assert_eq!(answer.to_hex().as_str(), plain);
        assert_eq!(hash_with(Mode::Plain, msg).as_bytes(), answer.as_bytes());
        assert_eq!(hash_with(Mode::Keyed(KEY), msg).to_hex().as_str(), keyed);
        assert_eq!(hash_with(Mode::DeriveKey(CONTEXT), msg).to_hex().as_str(), derived);
        assert_eq!(hash_with(Mode::DeriveKeyWith(&prepared), msg).to_hex().as_str(), derived);
        assert_eq!(tree.hash(msg).as_bytes(), answer.as_bytes());
        assert_eq!(pinned.hash(msg).as_bytes(), answer.as_bytes());
        println!("{n} bytes: {plain}");
    }
}
