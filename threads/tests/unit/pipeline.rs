//! Unit tests for [`crate::pipeline`] (compiled under `#[cfg(all(test, not(shuttle)))]`).

use super::*;
use crate::pipeline_wire::{ACTION_SME2, MULTI_CUSTOM_BIT};
use crate::throughput::Batch;

#[test]
#[should_panic(expected = "the children are not siblings")]
fn the_piece_fold_refuses_swapped_values() {
    crate::initialize();
    let tree = TreeHasher::new(Mode::Plain);
    let left = Cv::at(ROOM_LEVEL, 0, [1; OUT_LEN]);
    let next = Cv::at(ROOM_LEVEL, 1, [2; OUT_LEN]);
    let last = LastCv::at(2 * (ROOM_LEN / CHUNK_LEN) as u64, 1, [3; OUT_LEN]);
    fold_multi_cvs(&tree, &[next, left], last, 2 * ROOM_LEN as u64 + 1);
}

#[test]
#[should_panic(expected = "the root's children hold")]
fn the_piece_fold_checks_the_submitted_length() {
    crate::initialize();
    let tree = TreeHasher::new(Mode::Plain);
    let left = Cv::at(ROOM_LEVEL, 0, [1; OUT_LEN]);
    let last = LastCv::at((ROOM_LEN / CHUNK_LEN) as u64, 1, [2; OUT_LEN]);
    fold_multi_cvs(&tree, &[left], last, ROOM_LEN as u64 + 2);
}

#[test]
fn aaa_unit_single_step_every_stage() {
    crate::initialize_multithreaded(None);
    let step_until = |source: &Source, cond: &dyn Fn() -> bool, what: &str| {
        for i in 0..200_000usize {
            let ran = source.run_waiting_action();
            if cond() {
                return;
            }
            if !ran && i % 64 == 63 {
                std::thread::yield_now();
            } else {
                core::hint::spin_loop();
            }
        }
        panic!("bounded step failed: {what}");
    };

    assert!(!in_block_on());
    block_on(core::future::poll_fn(|_| {
        assert!(in_block_on());
        Poll::Ready(())
    }));
    let _ = std::panic::catch_unwind(|| {
        block_on(async {
            assert!(in_block_on());
            panic!("unwind guard test");
        });
    });
    assert!(!in_block_on());

    // Exact power-of-two boundary for actions_cap = m*64 + (rooms+m+1) + g_cap:
    // (248, 15) -> 15872 + 264 + 248 = 16384; (248, 16) -> 16385 -> 32768.
    // On a one-thread pool (e.g. `taskset -c 0`), ticket slots stay 0 while
    // `loan_completed` sizes to `(messages * 64).next_power_of_two() / 64 = 256`.
    let has_workers = crate::lanes::pool_has_workers();
    let p_cap_exact = Pipeline::<usize>::new(Mode::Plain, Limits { messages: 248, rooms: 15 });
    assert_eq!(p_cap_exact.storage().slot.get().source.actions_len(), if has_workers { 16384 } else { 0 });
    assert_eq!(p_cap_exact.storage().slot.get().loan_completed.len(), 256);
    let p_cap_over = Pipeline::<usize>::new(Mode::Plain, Limits { messages: 248, rooms: 16 });
    assert_eq!(p_cap_over.storage().slot.get().source.actions_len(), if has_workers { 32768 } else { 0 });
    assert_eq!(p_cap_over.storage().slot.get().loan_completed.len(), if has_workers { 512 } else { 256 });
    drop((p_cap_exact, p_cap_over));

    let mut p = Pipeline::<usize>::new(Mode::Plain, Limits { messages: 4, rooms: 2 });
    let Poll::Ready(r_first) = poll_once(p.room()) else { panic!("room 0 ready") };
    let Poll::Ready(mut r) = poll_once(p.room()) else { panic!("room 1 ready") };
    assert_eq!(p.room_cursor, 0, "room_cursor wraps modulo rooms");
    drop(r_first);
    let Poll::Ready(mut m) = poll_once(p.message(1, None)) else { panic!("msg ready") };
    r.bytes_mut()[..ROOM_LEN].fill(0x33);
    p.commit(&mut m, &mut r, ROOM_LEN);
    drop(r);
    let pnode = p.room_streams[0].head_piece as usize;
    let src = &p.storage().slot.get().source;
    let pieces_ref = &p.storage().pieces;
    step_until(src, &|| pieces_ref[pnode].done.load(Ordering::Acquire), "dispatch_one + run_room_piece");
    p.end(m);
    assert_eq!(p.room_streams[0].head_piece, NONE, "end drained room piece");
    p.reap();
    assert_eq!(p.events.len(), 1, "reap moved completed event");
    match p.next_event() {
        Some(Event::Hashed { tag: 1, hash, owner: None }) => assert_eq!(hash, convenience::hash(&vec![0x33; ROOM_LEN])),
        _ => panic!("unexpected event"),
    }

    let mut p_short = Pipeline::<usize, Vec<u8>>::new(Mode::Plain, Limits { messages: 4, rooms: 0 });
    for round in 0..10usize {
        let ep = p_short.next_group_epoch;
        let Poll::Ready(ms) = poll_once(p_short.message(round, None)) else { panic!("short msg ready") };
        p_short.owned(ms, vec![round as u8; 128]);
        p_short.publish_open();
        let g = round % 4;
        let src = &p_short.storage().slot.get().source;
        let completed = &p_short.storage().slot.get().group_completed;
        step_until(src, &|| completed[g].load(Ordering::Acquire) >= ep, "publish_open + run_group");
        assert!(p_short.group_ready(g as u32, ep));
        let Some(Event::Hashed { tag, hash, owner: Some(_) }) = p_short.try_reap_one() else {
            panic!("try_reap_one ready");
        };
        assert_eq!(tag, round);
        assert_eq!(hash, convenience::hash(&vec![round as u8; 128]));
    }

    let mut p_multi = Pipeline::<usize, Vec<u8>>::new(Mode::Plain, Limits { messages: 2, rooms: 0 });
    let Poll::Ready(mm) = poll_once(p_multi.message(99, None)) else { panic!("multi msg ready") };
    p_multi.owned(mm, vec![0x44; MAX_SLOT_PIECES * TASK_LEN]);
    assert!(matches!(unsafe { (*p_multi.storage().multi[0].get()).kind }, MultiKind::Slice { piece_level, .. } if piece_level == level_of(TASK_LEN as u64)));
    let src = &p_multi.storage().slot.get().source;
    let sd = &p_multi.storage().slot_done;
    step_until(src, &|| sd[0].load(Ordering::Acquire), "dispatch_many + run_multi_piece");
    assert!(p_multi.try_reap_one().is_some(), "run_multi_piece completed all pieces");
    drop(p_multi);

    let mut p_meta = Pipeline::<usize>::new(Mode::Plain, Limits { messages: 4, rooms: 1 });
    let Poll::Ready(ma) = poll_once(p_meta.message(1, None)) else { panic!() };
    assert_eq!(p_meta.open_messages, 1);
    p_meta.abort(ma);
    assert_eq!(p_meta.open_messages, 0);
    let _ = p_meta.next_event();

    let Poll::Ready(mb) = poll_once(p_meta.message(2, None)) else { panic!() };
    assert_eq!(p_meta.open_messages, 1);
    p_meta.batch(mb, OwnedBatch::new(1024, 128), vec![[0u8; 32]; 128].into_boxed_slice());
    assert_eq!(p_meta.open_messages, 0);
    assert!(matches!(p_meta.slots[1].kind, SlotKind::WaitBatch { group: NONE, .. }));
    assert!(matches!(unsafe { (*p_meta.storage().multi[1].get()).kind }, MultiKind::Batch { per_part: 64, .. }));
    let src = &p_meta.storage().slot.get().source;
    let sd = &p_meta.storage().slot_done;
    step_until(src, &|| sd[1].load(Ordering::Acquire), "batch 128 multi");
    let _ = p_meta.try_reap_one();

    let Poll::Ready(mb64) = poll_once(p_meta.message(3, None)) else { panic!() };
    p_meta.batch(mb64, OwnedBatch::new(1024, 64), vec![[0u8; 32]; 64].into_boxed_slice());
    assert!(matches!(p_meta.slots[2].kind, SlotKind::WaitBatch { group: NONE, .. }));
    let src = &p_meta.storage().slot.get().source;
    let sd = &p_meta.storage().slot_done;
    step_until(src, &|| sd[2].load(Ordering::Acquire), "batch 64 multi");
    let _ = p_meta.try_reap_one();
    drop(p_meta);

    {
        let mut p_wb = Pipeline::<usize>::new(Mode::Plain, Limits { messages: 1, rooms: 0 });
        let Poll::Ready(m0) = poll_once(p_wb.message(0, None)) else { panic!() };
        p_wb.end(m0);
        p_wb.reap();
        let ep = p_wb.next_group_epoch;
        let Poll::Ready(m1) = poll_once(p_wb.message(1, None)) else { panic!() };
        p_wb.batch(m1, OwnedBatch::new(64, 1), vec![[0u8; 32]; 1].into_boxed_slice());
        p_wb.publish_open();
        let src = &p_wb.storage().slot.get().source;
        let completed = &p_wb.storage().slot.get().group_completed;
        step_until(src, &|| completed[0].load(Ordering::Acquire) >= ep, "WaitBatch drop setup");
    }
    {
        let mut p_forget = Pipeline::<usize>::new(Mode::Plain, Limits { messages: 2, rooms: 1 });
        let Poll::Ready(mut m0) = poll_once(p_forget.message(0, None)) else { panic!() };
        let Poll::Ready(mut r0) = poll_once(p_forget.room()) else { panic!() };
        p_forget.commit(&mut m0, &mut r0, 64);
        drop(r0);
        core::mem::forget(m0);
    }
}

use crate::convenience;

fn drain_all<T, B, P>(pipeline: &mut Pipeline<T, B, P>, want: usize) -> Vec<Event<T, B, P>> {
    let mut out = Vec::with_capacity(want);
    while out.len() < want {
        if let Some(ev) = pipeline.next_event() {
            out.push(ev);
        } else {
            block_on(pipeline.ready());
        }
    }
    out
}

#[test]
fn rooms_owned_lent_and_modes_match_reference_across_boundaries() {
    crate::initialize_multithreaded(None);
    let max_len = (5 << 20) + 123;
    let mut input = vec![0u8; max_len];
    crate::test::paint_test_input(&mut input);
    let key = [0x5Au8; 32];
    let ctx_key = crate::throughput::context_key("pipeline modes");
    let lens = [
        0,
        1,
        63,
        64,
        65,
        1023,
        1024,
        1025,
        16 * 1024,
        ROOM_LEN - 1,
        ROOM_LEN,
        ROOM_LEN + 1,
        2 * ROOM_LEN,
        3 * ROOM_LEN + 77,
        200_000,
        1 << 20,
        (4 << 20) + 7,
        max_len,
    ];

    // The same limits across modes exercise the reuse of PipeSlot.
    for mode in [Mode::Plain, Mode::Keyed(&key), Mode::DeriveKey("pipeline derive"), Mode::DeriveKeyWith(&ctx_key)] {
        let expected = lens.map(|len| {
            let bytes = &input[..len];
            match mode {
                Mode::Plain => *blake3::hash(bytes).as_bytes(),
                Mode::Keyed(key) => *blake3::keyed_hash(key, bytes).as_bytes(),
                Mode::DeriveKey(context) => blake3::derive_key(context, bytes),
                Mode::DeriveKeyWith(_) => blake3::derive_key("pipeline modes", bytes),
            }
        });
        let mut pipe: Pipeline<_> = Pipeline::new(mode, Limits { messages: 4, rooms: 3 });
        for (idx, &len) in lens.iter().enumerate() {
            block_on(async {
                let mut m = pipe.message(idx, Some(len as u64)).await;
                let mut pos = 0;
                if len == 0 && idx % 2 == 1 {
                    let mut r = pipe.room().await;
                    pipe.commit(&mut m, &mut r, 0);
                }
                while pos < len {
                    let mut r = pipe.room().await;
                    let n = (len - pos).min(ROOM_LEN);
                    r.bytes_mut()[..n].copy_from_slice(&input[pos..pos + n]);
                    pipe.commit(&mut m, &mut r, n);
                    pos += n;
                }
                pipe.end(m);
            });
            if idx % 3 == 2 {
                for ev in drain_all(&mut pipe, 3) {
                    match ev {
                        Event::Hashed { tag, hash, owner: None } => {
                            assert_eq!(*hash.as_bytes(), expected[tag], "room len={}", lens[tag]);
                        }
                        _ => panic!("unexpected event"),
                    }
                }
            }
        }
        let rem = lens.len() % 3;
        for ev in drain_all(&mut pipe, rem) {
            if let Event::Hashed { tag, hash, .. } = ev {
                assert_eq!(*hash.as_bytes(), expected[tag]);
            } else {
                panic!("unexpected event");
            }
        }
        drop(pipe);

        let mut owned_pipe = Pipeline::<usize, Vec<u8>>::new(mode, Limits { messages: 6, rooms: 0 });
        for (idx, &len) in lens.iter().enumerate() {
            while owned_pipe.events.len() == 6 || owned_pipe.free_slots.is_empty() {
                if let Some(Event::Hashed { tag, hash, owner: Some(buf) }) = owned_pipe.next_event() {
                    assert_eq!(buf.len(), lens[tag]);
                    assert_eq!(*hash.as_bytes(), expected[tag]);
                } else {
                    block_on(owned_pipe.ready());
                }
            }
            let m = block_on(owned_pipe.message(idx, None));
            owned_pipe.owned(m, input[..len].to_vec());
        }
        while !owned_pipe.end_queue.is_empty() || !owned_pipe.events.is_empty() {
            if let Some(Event::Hashed { tag, hash, owner: Some(buf) }) = owned_pipe.next_event() {
                assert_eq!(buf.len(), lens[tag]);
                assert_eq!(*hash.as_bytes(), expected[tag]);
            } else {
                block_on(owned_pipe.ready());
            }
        }
        drop(owned_pipe);

        let mut lent_pipe: Pipeline<_> = Pipeline::new(mode, Limits { messages: 2, rooms: 0 });
        for (idx, &len) in lens.iter().enumerate() {
            let slice = &input[..len];
            let m = block_on(lent_pipe.message(idx, None));
            let guard = unsafe { lent_pipe.lent(m, slice) };
            block_on(lent_pipe.ready());
            drop(guard);
            match lent_pipe.next_event() {
                Some(Event::Hashed { tag, hash, owner: None }) => {
                    assert_eq!(tag, idx);
                    assert_eq!(*hash.as_bytes(), expected[tag], "lent len={len}");
                }
                _ => panic!("expected Hashed"),
            }
        }
    }
}

#[test]
fn inline_array_owner_never_aliases_or_corrupts() {
    let mut pipe = Pipeline::<usize, [u8; 100]>::new(Mode::Plain, Limits { messages: 8, rooms: 0 });
    for i in 0..32usize {
        while pipe.free_slots.is_empty() {
            if let Some(Event::Hashed { tag, hash, owner: Some(arr) }) = pipe.next_event() {
                assert_eq!(arr, [tag as u8; 100]);
                assert_eq!(hash, convenience::hash(&[tag as u8; 100]));
            } else {
                block_on(pipe.ready());
            }
        }
        let m = block_on(pipe.message(i, None));
        pipe.owned(m, [i as u8; 100]);
    }
    while !pipe.end_queue.is_empty() || !pipe.events.is_empty() {
        if let Some(Event::Hashed { tag, hash, owner: Some(arr) }) = pipe.next_event() {
            assert_eq!(arr, [tag as u8; 100]);
            assert_eq!(hash, convenience::hash(&[tag as u8; 100]));
        } else {
            block_on(pipe.ready());
        }
    }
}

#[test]
fn shared_room_many_short_messages_and_fifo_room_cycling() {
    let mut pipe: Pipeline<_> = Pipeline::new(Mode::Plain, Limits { messages: 8, rooms: 3 });
    let mut room = block_on(pipe.room());
    assert_eq!(room.len(), ROOM_LEN);
    assert_eq!(room.as_mut_ptr() as usize % 64, 0);

    let count = 1500usize;
    let mut pulled = Vec::with_capacity(count);
    for i in 0..count {
        let msg_len = (i * 13) % 200;
        if room.len() < msg_len {
            drop(room);
            room = block_on(pipe.room());
        }
        while pipe.free_slots.is_empty() {
            if let Some(ev) = pipe.next_event() {
                pulled.push(ev);
            } else {
                block_on(pipe.ready());
            }
        }
        let mut m = block_on(pipe.message((i, msg_len), None));
        let pat = (i as u8).wrapping_mul(7);
        room.bytes_mut()[..msg_len].fill(pat);
        pipe.commit(&mut m, &mut room, msg_len);
        assert_eq!(room.as_mut_ptr() as usize % 64, 0, "room stays 64-byte aligned");
        pipe.end(m);
    }
    drop(room);
    while pulled.len() < count {
        if let Some(ev) = pipe.next_event() {
            pulled.push(ev);
        } else {
            block_on(pipe.ready());
        }
    }
    for (idx, ev) in pulled.into_iter().enumerate() {
        match ev {
            Event::Hashed { tag: (i, len), hash, owner: None } => {
                assert_eq!(i, idx);
                let pat = (i as u8).wrapping_mul(7);
                assert_eq!(hash, convenience::hash(&vec![pat; len]));
            }
            _ => panic!("unexpected event"),
        }
    }

    // FIFO ring cycling check: rooms cycle 0 -> 1 -> 2 -> 0 -> 1 -> 2, cooling cache lines before reuse.
    let mut seen = Vec::new();
    for _ in 0..6 {
        let r = block_on(pipe.room());
        seen.push(r.index);
        drop(r);
    }
    for w in seen.windows(3) {
        assert!(w[0] != w[1] && w[1] != w[2] && w[0] != w[2], "rooms cycle around all 3 before reuse: {seen:?}");
    }
}

#[test]
fn interleaved_messages_deliver_in_end_order_and_handle_aborts() {
    let mut pipe: Pipeline<_> = Pipeline::new(Mode::Plain, Limits { messages: 4, rooms: 4 });
    let data_a = vec![0xAAu8; 3 * ROOM_LEN + 500];
    let data_b = vec![0xBBu8; 900];
    let data_c = vec![0xCCu8; 2 * ROOM_LEN + 100];

    block_on(async {
        let mut a = pipe.message("A", None).await;
        let mut b = pipe.message("B", None).await;
        let mut c = pipe.message("C", None).await;

        let mut r = pipe.room().await;
        r.bytes_mut().copy_from_slice(&data_a[..ROOM_LEN]);
        pipe.commit(&mut a, &mut r, ROOM_LEN);
        drop(r);

        let mut r = pipe.room().await;
        r.bytes_mut().copy_from_slice(&data_c[..ROOM_LEN]);
        pipe.commit(&mut c, &mut r, ROOM_LEN);
        drop(r);

        let mut r = pipe.room().await;
        r.bytes_mut()[..data_b.len()].copy_from_slice(&data_b);
        pipe.commit(&mut b, &mut r, data_b.len());
        drop(r);

        pipe.end(b);
        pipe.abort(c);

        for chunk in data_a[ROOM_LEN..].chunks(ROOM_LEN) {
            let mut r = pipe.room().await;
            r.bytes_mut()[..chunk.len()].copy_from_slice(chunk);
            pipe.commit(&mut a, &mut r, chunk.len());
        }
        pipe.end(a);
    });

    let events = drain_all(&mut pipe, 3);
    match &events[0] {
        Event::Hashed { tag: "B", hash, .. } => assert_eq!(*hash, convenience::hash(&data_b)),
        _ => panic!("expected B first"),
    }
    match &events[1] {
        Event::Aborted { tag: "C", owner: None } => {}
        _ => panic!("expected C aborted second"),
    }
    match &events[2] {
        Event::Hashed { tag: "A", hash, .. } => assert_eq!(*hash, convenience::hash(&data_a)),
        _ => panic!("expected A third"),
    }
}

#[test]
fn batches_empty_small_and_large_match_hash_many() {
    let mut pipe: Pipeline<_> = Pipeline::new(Mode::Plain, Limits { messages: 8, rooms: 0 });
    for (tag, (msg_len, count)) in [(64, 0), (0, 5), (64, 16), (100, 33), (64, 2048), (300, 600)].into_iter().enumerate() {
        let mut batch = OwnedBatch::new(msg_len, count);
        for i in 0..count {
            let msg = vec![(i as u8).wrapping_add(tag as u8); msg_len];
            batch.set(i, &msg);
        }
        let digests = vec![[0u8; 32]; count].into_boxed_slice();
        let m = block_on(pipe.message((tag, msg_len, count), None));
        pipe.batch(m, batch, digests);
    }

    for ev in drain_all(&mut pipe, 6) {
        match ev {
            Event::Batch { tag: (tag, msg_len, count), batch, digests } => {
                assert_eq!(batch.len(), count);
                assert_eq!(digests.len(), count);
                for i in 0..count {
                    let want = convenience::hash(&vec![(i as u8).wrapping_add(tag as u8); msg_len]);
                    assert_eq!(digests[i], *want.as_bytes());
                }
            }
            _ => panic!("expected Batch"),
        }
    }
}

/// A Pipeline frees its per-pipeline `PipeStorage` cleanly on drop while
/// reusing its small `'static` `PipeSlot` across Pipelines — even across
/// different `Limits.rooms` and `Limits.messages` within the same
/// power-of-two action tier — and each Pipeline hashes in its own mode
/// (#399, #465).
#[test]
fn a_pipelines_slot_is_reused_while_its_storage_is_freed() {
    crate::initialize_multithreaded(None);
    let live_before = LIVE_STORAGES.load(Ordering::Relaxed);
    let limits = Limits { messages: 3, rooms: 2 };
    let first = Pipeline::<usize, Vec<u8>>::new(Mode::Plain, limits);
    let slot: *const PipeSlot = first.storage().slot.get();
    assert_eq!(LIVE_STORAGES.load(Ordering::Relaxed), live_before + 1);
    drop(first);
    assert_eq!(LIVE_STORAGES.load(Ordering::Relaxed), live_before, "first PipeStorage freed on drop");
    let key = [9u8; 32];
    let mut second = Pipeline::<usize, Vec<u8>>::new(Mode::Keyed(&key), limits);
    assert_eq!(second.storage().slot.get() as *const PipeSlot, slot, "the next Pipeline reuses the PipeSlot");
    let m = block_on(second.message(0, None));
    second.owned(m, vec![5u8; 1 << 20]);
    match drain_all(&mut second, 1).pop().unwrap() {
        Event::Hashed { hash, .. } => assert_eq!(hash, convenience::hash_with(Mode::Keyed(&key), &vec![5u8; 1 << 20]), "in its own mode"),
        _ => panic!("expected Hashed"),
    }
    drop(second);
    assert_eq!(LIVE_STORAGES.load(Ordering::Relaxed), live_before, "second PipeStorage freed on drop");
    // A Pipeline with different rooms and messages in the same action tier
    // still reuses the same PipeSlot while allocating and freeing its own PipeStorage.
    let mut larger = Pipeline::<usize, Vec<u8>>::new(Mode::Plain, Limits { messages: 10, rooms: 5 });
    assert_eq!(larger.storage().slot.get() as *const PipeSlot, slot, "the PipeSlot serves different Limits in the same action tier");
    for tag in 0..10 {
        let m = block_on(larger.message(tag, None));
        larger.owned(m, vec![tag as u8; 300_000]);
    }
    for event in drain_all(&mut larger, 10) {
        match event {
            Event::Hashed { tag, hash, .. } => assert_eq!(hash, convenience::hash(&vec![tag as u8; 300_000])),
            _ => panic!("expected Hashed"),
        }
    }
    drop(larger);
    assert_eq!(LIVE_STORAGES.load(Ordering::Relaxed), live_before, "larger PipeStorage freed on drop");
}

#[test]
fn event_backpressure_holds_excess_completions_in_slots_without_loss() {
    let mut pipe = Pipeline::<usize, Vec<u8>>::new(Mode::Plain, Limits { messages: 2, rooms: 0 });
    for i in 0..2 {
        let m = block_on(pipe.message(i, None));
        pipe.owned(m, vec![i as u8; 128]);
    }
    block_on(pipe.ready());
    while pipe.events.len() < 2 {
        if !pipe.storage().slot.get().source.run_waiting_action() {
            pipe.storage().slot.get().source.wake_for_waiting();
            std::thread::yield_now();
        }
        pipe.reap();
    }
    for i in 2..4 {
        let m = block_on(pipe.message(i, None));
        pipe.owned(m, vec![i as u8; 128]);
    }
    pipe.publish_open();
    while pipe.has_in_flight_work() {
        if !pipe.storage().slot.get().source.run_waiting_action() {
            pipe.storage().slot.get().source.wake_for_waiting();
            std::thread::yield_now();
        }
    }
    pipe.reap();
    assert_eq!(pipe.events.len(), 2, "events capped at limits.messages");
    assert_eq!(pipe.end_queue.len(), 2, "wave 2 holds its slots until pulled");

    let all = drain_all(&mut pipe, 4);
    for (i, ev) in all.into_iter().enumerate() {
        match ev {
            Event::Hashed { tag, hash, owner: Some(v) } => {
                assert_eq!(tag, i);
                assert_eq!(hash, convenience::hash(&v));
            }
            _ => panic!("expected Hashed"),
        }
    }
}

#[test]
fn guard_pages_catch_any_underread_or_overread_on_owned_and_lent() {
    struct GuardedBytes {
        _g: crate::test::guard::Guarded,
        ptr: *const u8,
        len: usize,
    }
    impl GuardedBytes {
        fn new(len: usize, at_end: bool) -> Self {
            let mut g = crate::test::guard::filled(len, at_end);
            let ptr = g.bytes().as_ptr();
            GuardedBytes { _g: g, ptr, len }
        }
    }
    impl AsRef<[u8]> for GuardedBytes {
        fn as_ref(&self) -> &[u8] {
            unsafe { core::slice::from_raw_parts(self.ptr, self.len) }
        }
    }

    let mut pipe = Pipeline::<usize, GuardedBytes, Batch<'static>>::new(Mode::Plain, Limits { messages: 2, rooms: 0 });
    for at_end in [false, true] {
        for len in [0, 1, 63, 64, 65, 1024, 16 * 1024, ROOM_LEN, ROOM_LEN + 65] {
            let gb = GuardedBytes::new(len, at_end);
            let want = convenience::hash(gb.as_ref());

            let m = block_on(pipe.message(len, None));
            let guard = unsafe { pipe.lent(m, gb.as_ref()) };
            block_on(pipe.ready());
            drop(guard);
            match pipe.next_event() {
                Some(Event::Hashed { hash, owner: None, .. }) => assert_eq!(hash, want, "lent len={len} at_end={at_end}"),
                _ => panic!("expected Hashed"),
            }

            let m = block_on(pipe.message(len, None));
            pipe.owned(m, gb);
            block_on(pipe.ready());
            match pipe.next_event() {
                Some(Event::Hashed { hash, owner: Some(back), .. }) => {
                    assert_eq!(back.as_ref().len(), len);
                    assert_eq!(hash, want, "owned len={len} at_end={at_end}");
                }
                _ => panic!("expected Hashed"),
            }
        }

        let count = 65;
        let gb_batch = GuardedBytes::new(count * CHUNK_LEN, at_end);
        let blocks: &'static [crate::throughput::Block] =
            unsafe { core::mem::transmute(crate::throughput::Block::from_bytes(gb_batch.as_ref()).expect("guard-page batch starts aligned")) };
        let m = block_on(pipe.message(count, None));
        pipe.batch(m, Batch::from_blocks(blocks, CHUNK_LEN), vec![[0u8; 32]; count].into_boxed_slice());
        block_on(pipe.ready());
        match pipe.next_event() {
            Some(Event::Batch { batch, digests, .. }) => {
                for i in 0..count {
                    assert_eq!(digests[i], *convenience::hash(&gb_batch.as_ref()[i * CHUNK_LEN..][..CHUNK_LEN]).as_bytes());
                }
                let _ = batch;
            }
            _ => panic!("expected Batch"),
        }
        drop(gb_batch);
    }
}

#[test]
#[should_panic(expected = "Limits.messages must be at least 1")]
fn contract_zero_messages_panics() {
    let _ = Pipeline::<()>::new(Mode::Plain, Limits { messages: 0, rooms: 1 });
}

#[test]
fn contract_limits_beyond_what_an_action_names_panic() {
    // Test the allocation-free capacity validator directly so even a
    // regression in the check cannot trigger a multi-GiB allocation on the
    // test host; covers exact boundaries, wrapping sum, and just-below.
    assert_eq!(pipeline_capacities(Limits { messages: (1 << 29) - 2, rooms: 0 }).0, 0);
    assert_eq!(pipeline_capacities(Limits { messages: 64, rooms: 0 }), (0, 64, 64 * MAX_SLOT_PIECES));
    assert_eq!(pipeline_capacities(Limits { messages: 63, rooms: 1 }), (65, 63, 63 * MAX_SLOT_PIECES + 65 + 63));
    for limits in [
        Limits { messages: (1 << 29) - 1, rooms: 0 },
        Limits { messages: 1 << 29, rooms: 0 },
        Limits { messages: 1, rooms: (1 << 29) - 2 },
        Limits { messages: 1, rooms: usize::MAX },
    ] {
        let refused = std::panic::catch_unwind(|| pipeline_capacities(limits)).err().expect("limits past 29 bits are refused");
        let why = refused.downcast_ref::<&str>().copied().map(String::from).or_else(|| refused.downcast_ref::<String>().cloned()).unwrap_or_default();
        assert!(why.contains("Pipeline Limits beyond what an action can name"), "{limits:?}: {why}");
    }
    // End-to-end constructor check on wrapping limit.
    let refused = std::panic::catch_unwind(|| Pipeline::<()>::new(Mode::Plain, Limits { messages: 1, rooms: usize::MAX }))
        .err()
        .expect("constructor refuses limits past 29 bits");
    let why = refused.downcast_ref::<&str>().copied().map(String::from).or_else(|| refused.downcast_ref::<String>().cloned()).unwrap_or_default();
    assert!(why.contains("Pipeline Limits beyond what an action can name"), "{why}");
}

#[test]
fn ring_enforces_hard_capacity_limit() {
    for cap in [0usize, 1, 3] {
        let mut ring = IndexRing::new(cap);
        for i in 0..cap {
            ring.push_back(u32::try_from(i).unwrap());
        }
        let over = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| ring.push_back(99)));
        assert!(over.is_err(), "IndexRing::push_back must panic past cap {cap}");
        let drained: Vec<u32> = std::iter::from_fn(|| ring.pop_front()).collect();
        let want: Vec<u32> = (0..cap).map(|i| u32::try_from(i).unwrap()).collect();
        assert_eq!(drained, want, "IndexRing contents preserved after rejected over-push at cap {cap}");
    }
    // Wrap-around fill, over-push rejection, and full FIFO drain past `head == cap`.
    let mut wrap = IndexRing::new(3);
    wrap.push_back(10);
    wrap.push_back(20);
    assert_eq!(wrap.pop_front(), Some(10));
    wrap.push_back(30);
    wrap.push_back(40);
    assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| wrap.push_back(50))).is_err(), "wrapped IndexRing must reject over-push");
    assert_eq!(wrap.front(), Some(&20));
    let wrap_drained: Vec<u32> = std::iter::from_fn(|| wrap.pop_front()).collect();
    assert_eq!(wrap_drained, vec![20, 30, 40]);
    assert!(wrap.is_empty() && wrap.front().is_none() && wrap.pop_front().is_none());
    // Capacity above u32::MAX / 2 must be refused so `head + len` cannot overflow.
    let cap_too_big = std::panic::catch_unwind(|| IndexRing::new((u32::MAX / 2) as usize + 1));
    assert!(cap_too_big.is_err(), "IndexRing::new must reject cap > u32::MAX / 2");
    assert_eq!(IndexRing::new(257).capacity(), 257);

    // EventRing rejects ZSTs, enforces non-reallocation at backing capacity,
    // and never over-reserves past `VecDeque::with_capacity`.
    assert!(std::panic::catch_unwind(|| EventRing::<()>::new(3)).is_err(), "EventRing::new must reject ZSTs");
    for cap in [0usize, 1, 3] {
        let mut ev_ring = EventRing::<u32>::new(cap);
        let backing = ev_ring.capacity();
        for i in 0..backing {
            ev_ring.push_back(u32::try_from(i).unwrap());
        }
        let over = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| ev_ring.push_back(99)));
        assert!(over.is_err(), "EventRing::push_back must panic past backing cap {backing}");
        let drained: Vec<u32> = std::iter::from_fn(|| ev_ring.pop_front()).collect();
        let want: Vec<u32> = (0..backing).map(|i| u32::try_from(i).unwrap()).collect();
        assert_eq!(drained, want, "EventRing contents preserved after rejected over-push");
    }
    assert_eq!(EventRing::<u32>::new(257).capacity(), std::collections::VecDeque::<u32>::with_capacity(257).capacity());
    assert_eq!(core::mem::size_of::<IndexRing>(), 2 * core::mem::size_of::<usize>() + 8);
    assert_eq!(core::mem::size_of::<EventRing<Event<usize, (), OwnedBatch>>>(), 4 * core::mem::size_of::<usize>());
}

#[test]
fn roomless_action_tier_boundary_64_vs_65() {
    // Run in an isolated 2-thread subprocess so worker action-ring tier
    // boundaries (64 -> 4,096 actions; 65 -> 8,192 actions) are always
    // verified even when the test binary runs under a 1-CPU affinity mask.
    const ENV: &str = "BLAKE3_PIPELINE_ROOMLESS_TIER_2T";
    if std::env::var_os(ENV).is_some() {
        crate::initialize_multithreaded(core::num::NonZeroUsize::new(2));
        let p64 = Pipeline::<usize>::new(Mode::Plain, Limits { messages: 64, rooms: 0 });
        assert_eq!(p64.storage().slot.get().source.actions_len(), 4096);
        assert_eq!(p64.storage().slot.get().loan_completed.len(), 64);
        assert!(p64.storage().pieces.is_empty());
        drop(p64);
        let p65 = Pipeline::<usize>::new(Mode::Plain, Limits { messages: 65, rooms: 0 });
        assert_eq!(p65.storage().slot.get().source.actions_len(), 8192);
        assert_eq!(p65.storage().slot.get().loan_completed.len(), 128);
        assert!(p65.storage().pieces.is_empty());
        return;
    }
    let exe = std::env::current_exe().unwrap();
    let out = std::process::Command::new(&exe)
        .env(ENV, "1")
        .args(["--exact", "pipeline::test::roomless_action_tier_boundary_64_vs_65", "--nocapture"])
        .output()
        .unwrap();
    let stdout = std::string::String::from_utf8_lossy(&out.stdout);
    let stderr = std::string::String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success() && stdout.contains("1 passed"),
        "roomless 2-thread tier check failed: status={:?}\nstdout:\n{stdout}\nstderr:\n{stderr}",
        out.status
    );
}

fn poll_once<F: Future>(f: F) -> Poll<F::Output> {
    let mut cx = Context::from_waker(Waker::noop());
    core::pin::pin!(f).poll(&mut cx)
}

#[test]
#[should_panic(expected = "all 1 message slots are held open")]
fn contract_message_deadlock_all_open_panics() {
    let mut pipe: Pipeline<_> = Pipeline::new(Mode::Plain, Limits { messages: 1, rooms: 0 });
    let _a = block_on(pipe.message(1, None));
    let _ = poll_once(pipe.message(2, None));
}

#[test]
#[should_panic(expected = "finished events wait to be pulled")]
fn contract_message_deadlock_events_full_panics() {
    let mut pipe: Pipeline<_> = Pipeline::new(Mode::Plain, Limits { messages: 1, rooms: 0 });
    let a = block_on(pipe.message(1, None));
    pipe.end(a);
    block_on(pipe.ready());
    let b = block_on(pipe.message(2, None));
    pipe.end(b);
    let _ = poll_once(pipe.message(3, None));
}

/// A Room that takes empty commits never gives out its last credit:
/// while the caller holds it, no second Room is made over its bytes
/// (BLAKE3 #418: an empty commit moves the Room on by nothing, so one
/// Room can take them without end, and after ROOM_CREDITS of them the
/// pool counted it free). The Room here starts a few credits from the
/// end, where a billion commits would bring it.
#[test]
fn a_room_held_through_its_last_credits_is_not_handed_out_again() {
    crate::initialize_multithreaded(None);
    let mut pipe = Pipeline::<u32>::new(Mode::Plain, Limits { messages: 2, rooms: 3 });
    block_on(async {
        let mut room = pipe.room().await;
        room.spend_all_but(4);
        // At each count of empty commits around the last credit: the
        // other two Rooms, taken and given back until the pool has
        // looked again at which are free.
        for n in 0..12u32 {
            let mut m = pipe.message(n, None).await;
            pipe.commit(&mut m, &mut room, 0);
            pipe.end(m);
            loop {
                match pipe.next_event() {
                    Some(Event::Hashed { tag, hash, .. }) => {
                        assert_eq!((tag, hash), (n, crate::convenience::hash(b"")));
                        break;
                    }
                    Some(_) => {}
                    None => pipe.ready().await,
                }
            }
            // Its commits all finished: the pool holds what the Room
            // has yet to give out, no more and no less (with more, the
            // Room would never be free again once dropped).
            let held = room.storage().rooms.refs[room.index as usize].load(Ordering::SeqCst);
            assert_eq!(held, ROOM_CREDITS - room.commits as usize, "after {} empty commits", n + 1);
            for _ in 0..4 {
                let (a, b) = (pipe.room().await, pipe.room().await);
                assert!(a.index != room.index && b.index != room.index, "two Rooms over the same bytes, after {} empty commits", n + 1);
            }
        }
        assert_eq!(room.len(), ROOM_LEN, "empty commits use none of it");
        drop(room);
        // All three are free again, each one Room.
        let (a, b, c) = (pipe.room().await, pipe.room().await, pipe.room().await);
        assert!(a.index != b.index && b.index != c.index && a.index != c.index);
    });
}

/// Multiple Rooms outliving their Pipeline hold `PipeStorage::holders`
/// until the last surviving Room drops, then free `PipeStorage` cleanly
/// while `PipeSlot` returns immediately on `Pipeline::drop`. Completed
/// `Lent` guards read monotonic completion lines on `'static PipeSlot` and
/// do not pin `PipeStorage` (#465, #494).
#[test]
fn surviving_rooms_and_lent_free_storage_after_pipeline_drop() {
    crate::initialize_multithreaded(None);
    let live_before = LIVE_STORAGES.load(Ordering::Relaxed);
    let short = [0xABu8; 128];
    let long = vec![0xCDu8; TASK_LEN + 4096];
    let mut pipe = Pipeline::<u32>::new(Mode::Plain, Limits { messages: 4, rooms: 4 });
    let slot: *const PipeSlot = pipe.storage().slot.get();
    let (r0, r1) = block_on(async { (pipe.room().await, pipe.room().await) });
    let (i0, i1) = (r0.index as usize, r1.index as usize);
    assert_eq!(r0.storage().holders.load(Ordering::SeqCst), 1, "live Rooms do not bump holders while Pipeline lives");
    // Submit the long loan FIRST so it occupies slot 0 (`loan_completed[0]`),
    // matching the slot used on reuse below.
    let m_long = block_on(pipe.message(2, None));
    let lent_long = unsafe { pipe.lent(m_long, &long) };
    let m_short = block_on(pipe.message(1, None));
    let lent_short = unsafe { pipe.lent(m_short, &short) };
    assert_eq!(r0.storage().holders.load(Ordering::SeqCst), 1, "Lent guards do not bump PipeStorage::holders");
    let _ = drain_all(&mut pipe, 2);
    drop(pipe);
    // `PipeSlot` is already back in `FREE_PIPE_SLOTS` while `PipeStorage`
    // stays alive for the two surviving `Room`s only (not `Lent` guards).
    assert_eq!(LIVE_STORAGES.load(Ordering::Relaxed), live_before + 1);
    assert_eq!(r0.storage().holders.load(Ordering::SeqCst), 2, "only the two surviving Rooms hold PipeStorage");
    for i in 0..4 {
        let v = r0.storage().rooms.refs[i].load(Ordering::SeqCst);
        if i == i0 || i == i1 {
            assert_eq!(v, ROOM_CLOSING_BIT | ROOM_CREDITS, "surviving room {i} stamped");
        } else {
            assert_eq!(v, ROOM_CLOSING_BIT, "idle room {i} stamped with closing bit");
        }
    }
    let mut next = Pipeline::<u32>::new(Mode::Plain, Limits { messages: 2, rooms: 4 });
    assert_eq!(next.storage().slot.get() as *const PipeSlot, slot, "PipeSlot returned on Pipeline::drop");
    for i in 0..4 {
        assert_eq!(next.storage().rooms.refs[i].load(Ordering::SeqCst), 0);
    }
    // Reusing `PipeSlot` must advance multi-piece `loan_completed[0]`
    // strictly beyond the prior Pipeline's nonzero completed loan epoch.
    let prev_loan_done = next.pipe_slot.loan_completed[0].load(Ordering::Acquire);
    assert_ne!(prev_loan_done, 0, "prior Pipeline must have completed a long loan on slot 0");
    let m_next_long = block_on(next.message(3, None));
    let lent_next_long = unsafe { next.lent(m_next_long, &long) };
    let _ = drain_all(&mut next, 1);
    let next_loan_done = next.pipe_slot.loan_completed[0].load(Ordering::Acquire);
    assert!(next_loan_done > prev_loan_done, "reused PipeSlot must advance loan_completed epoch: prev={prev_loan_done} next={next_loan_done}");
    drop(lent_next_long);
    drop(next);
    drop(r0);
    assert_eq!(r1.storage().holders.load(Ordering::SeqCst), 1);
    drop(r1);
    assert_eq!(LIVE_STORAGES.load(Ordering::Relaxed), live_before, "PipeStorage freed once last Room drops, even while Lent guards survive");
    drop(lent_short);
    drop(lent_long);
}

/// Creating and dropping Pipelines across 40 distinct `Limits.rooms` values
/// (the #465 reviewer scenario, 820 cumulative Rooms = 51.25 MiB) frees every
/// `PipeStorage` cleanly — even while another thread hammers
/// `hash_multithreaded` concurrently — and reuses at most one `PipeSlot`
/// per power-of-two action tier.
#[test]
fn varied_room_counts_free_every_storage_and_share_pipe_slots() {
    crate::initialize_multithreaded(None);
    let live_before = LIVE_STORAGES.load(Ordering::Relaxed);
    let slots_before = PIPE_SLOTS_MADE.load(Ordering::Relaxed);
    let stop = Arc::new(AtomicBool::new(false));
    let stop_bg = Arc::clone(&stop);
    let (tx, rx) = std::sync::mpsc::channel::<()>();
    let bg_input = crate::test::message(&vec![0x5Au8; 1 << 20]);
    let expected = convenience::hash(&vec![0x5Au8; 1 << 20]);
    let worker = std::thread::spawn(move || {
        while !stop_bg.load(Ordering::Relaxed) {
            assert_eq!(crate::throughput::hash_multithreaded(Mode::Plain, crate::throughput::Blocks::from(&bg_input[..])), expected);
            let _ = tx.send(());
        }
    });
    // Wait for one background hash before churn starts; a worker panic
    // disconnects `rx` immediately instead of spinning to timeout.
    rx.recv().expect("background worker completed initial hash");
    for rooms in 1usize..=40 {
        let room_u32 = u32::try_from(rooms).unwrap();
        let fill = u8::try_from(rooms).unwrap();
        let mut pipe = Pipeline::<u32>::new(Mode::Plain, Limits { messages: 4, rooms });
        let mut m = block_on(pipe.message(room_u32, None));
        let mut r = block_on(pipe.room());
        r.bytes_mut()[..64].fill(fill);
        pipe.commit(&mut m, &mut r, 64);
        drop(r);
        pipe.end(m);
        let evs = drain_all(&mut pipe, 1);
        match &evs[0] {
            Event::Hashed { hash, .. } => assert_eq!(*hash, convenience::hash(&[fill; 64])),
            _ => panic!("expected Hashed"),
        }
        // Mid-churn, observe a fresh background hash while `pipe` is still live.
        if rooms == 20 {
            while rx.try_recv().is_ok() {}
            rx.recv().expect("background worker completed hash while Pipeline was live");
        }
        drop(pipe);
    }
    stop.store(true, Ordering::Relaxed);
    worker.join().unwrap();
    assert_eq!(LIVE_STORAGES.load(Ordering::Relaxed), live_before, "all 40 PipeStorages freed");
    // messages=4, rooms=1..=40 -> actions_cap = 256 + (rooms+5) + 4 <= 305 <= 1024,
    // so all 40 distinct room counts share a single 1024-action PipeSlot.
    assert!(PIPE_SLOTS_MADE.load(Ordering::Relaxed) - slots_before <= 1, "single PipeSlot shared across all 40 room counts");
}

#[test]
fn public_types_preserve_auto_traits() {
    fn assert_send<T: Send>() {}
    fn assert_sync<T: Sync>() {}
    fn assert_unpin<T: Unpin>() {}
    fn assert_unwind<T: core::panic::UnwindSafe + core::panic::RefUnwindSafe>() {}
    assert_send::<Lent<'_>>();
    assert_sync::<Lent<'_>>();
    assert_unwind::<Lent<'_>>();
    assert_send::<Room>();
    assert_sync::<Room>();
    assert_send::<Pipeline<u32>>();
    assert_unpin::<Pipeline<core::marker::PhantomPinned>>();
    assert_unpin::<Pipeline<u32, core::marker::PhantomPinned>>();
    assert_send::<Message>();
    assert_sync::<Message>();
    assert_send::<Event<u32>>();
    assert_eq!(core::mem::size_of::<Lent<'_>>(), 16);
    assert_eq!(core::mem::size_of::<Option<Lent<'_>>>(), 16);
    assert_eq!(core::mem::size_of::<Room>(), 40);
    assert_eq!(core::mem::size_of::<Option<Room>>(), 40);
}

/// Clockless deterministic check of `acquire_free_group` predicates:
/// 1) When group 0 is assigned with stale `seen_group_epoch[0] < assigned`
///    and `group_completed[0] >= assigned`, `acquire_free_group` must
///    refresh `seen_group_epoch[0]` and return group 0 rather than skipping
///    to free group 1 (kills `< -> ==` and `< -> >`).
/// 2) When group 0 is assigned and still incomplete (`group_completed[0] <
///    assigned`), `acquire_free_group` must skip group 0 and return free
///    group 1 rather than overwriting group 0 (kills `== -> !=`).
#[test]
fn acquire_free_group_refreshes_stale_seen_and_skips_busy_group() {
    crate::initialize_multithreaded(None);
    let mut pipe = Pipeline::<usize>::new(Mode::Plain, Limits { messages: 4, rooms: 0 });
    let base_ep = pipe.pipe_slot.group_completed[0].load(Ordering::Acquire) + 1;
    // Advance `next_group_epoch` past the synthetic epochs we write so
    // returning this PipeSlot to `FREE_PIPE_SLOTS` preserves the invariant
    // `next_group_epoch > group_completed[g]` for future leases.
    pipe.next_group_epoch = base_ep + 2;

    // Case 1: group 0 completed, cached seen_group_epoch stale (< assigned), group 1 free.
    pipe.pipe_slot.group_completed[0].store(base_ep, Ordering::Release);
    pipe.assigned_group_epoch[0] = base_ep;
    pipe.seen_group_epoch[0] = 0;
    pipe.assigned_group_epoch[1] = 0;
    pipe.group_cursor = 0;
    assert_eq!(pipe.acquire_free_group(), 0, "stale seen_group_epoch must reload group_completed and reuse group 0");
    assert_eq!(pipe.assigned_group_epoch[0], 0);
    assert_eq!(pipe.seen_group_epoch[0], base_ep);

    // Case 2: group 0 assigned and NOT yet completed, group 1 free.
    pipe.assigned_group_epoch[0] = base_ep + 1;
    pipe.seen_group_epoch[0] = base_ep;
    pipe.assigned_group_epoch[1] = 0;
    pipe.group_cursor = 0;
    assert_eq!(pipe.acquire_free_group(), 1, "busy group 0 must be skipped in favor of free group 1");
    assert_eq!(pipe.assigned_group_epoch[0], base_ep + 1);
    // Clear synthetic busy state before drop so Pipeline::drop sees no in-flight group.
    pipe.assigned_group_epoch[0] = 0;
    assert!(pipe.next_group_epoch > pipe.pipe_slot.group_completed[0].load(Ordering::Relaxed));
}

/// Submitting 257 custom-mode short messages without reaping fills all 256
/// physical groups while `seen_group_epoch` is still 0; the 257th call to
/// `acquire_free_group` must reload `group_completed` (`seen < assigned`)
/// and deliver every keyed digest cleanly.
#[test]
fn no_reap_group_pressure_refreshes_seen_group_epoch() {
    crate::initialize_multithreaded(None);
    let key = [0x42u8; 32];
    let input_for = |i: usize| -> [u8; 32] {
        let mut buf = [0u8; 32];
        buf[..8].copy_from_slice(&(i as u64).to_le_bytes());
        buf[8..].fill((i & 0xFF) as u8);
        buf
    };
    let mut pipe = Pipeline::<usize, [u8; 32]>::new(Mode::Plain, Limits { messages: 257, rooms: 0 });
    for i in 0..257usize {
        let m = block_on(pipe.message_with(Mode::Keyed(&key), i, None));
        pipe.owned(m, input_for(i));
    }
    let evs = drain_all(&mut pipe, 257);
    for (i, ev) in evs.into_iter().enumerate() {
        match ev {
            Event::Hashed { tag, hash, .. } => {
                assert_eq!(tag, i);
                assert_eq!(hash.as_bytes(), blake3::keyed_hash(&key, &input_for(i)).as_bytes());
            }
            _ => panic!("expected Hashed"),
        }
    }
}

/// A commit that finds no piece node free takes back the finished ones
/// of every open message, not only its own. One message's later
/// pieces finish while a worker is still on an earlier one, and they
/// then hold every node; a commit to another message waited for ever,
/// even once all of them had finished (the 0.10 delta audit, BLAKE3
/// #461). The earlier piece is held back here by its done flag.
/// Without the taking back, the commit to the second message never
/// returns, and the run's clock ends the test (.config/nextest.toml).
#[test]
fn a_commit_takes_back_piece_nodes_another_open_message_holds() {
    crate::initialize_multithreaded(None);
    let data: Vec<u8> = (0..5 * ROOM_LEN).map(|i| (i % 251) as u8).collect();
    let mut pipe = Pipeline::<u32>::new(Mode::Plain, Limits { messages: 2, rooms: 2 });
    block_on(async {
        let mut a = pipe.message(0, None).await;
        let mut b = pipe.message(1, None).await;
        let mut held = NONE;
        for part in data.chunks_exact(ROOM_LEN) {
            let mut room = pipe.room().await;
            room.bytes_mut().copy_from_slice(part);
            pipe.commit(&mut a, &mut room, ROOM_LEN);
            if held == NONE {
                held = pipe.room_streams.iter().map(|stream| stream.head_piece).find(|&head| head != NONE).unwrap();
                // A lone action waits for its owner's next await
                // (publish_actions wakes a worker at two): run it
                // here, unless a worker that was awake has it.
                let done = &pipe.storage().pieces[held as usize].done;
                while !done.load(Ordering::SeqCst) {
                    if !pipe.storage().slot.get().source.run_waiting_action() {
                        std::thread::yield_now();
                    }
                }
                done.store(false, Ordering::SeqCst);
            }
        }
        assert!(pipe.free_pieces.is_empty(), "the first message holds every node");
        pipe.storage().pieces[held as usize].done.store(true, Ordering::SeqCst);
        // Two whole rooms: a piece each.
        for part in data[ROOM_LEN - 5..].chunks(ROOM_LEN).take(2) {
            let mut room = pipe.room().await;
            room.bytes_mut()[..part.len()].copy_from_slice(part);
            pipe.commit(&mut b, &mut room, part.len());
        }
        pipe.end(b);
        pipe.end(a);
    });
    let events = drain_all(&mut pipe, 2);
    let hashes: Vec<_> = events.iter().map(|event| if let Event::Hashed { tag, hash, .. } = event { (*tag, *hash) } else { panic!("a hash") }).collect();
    assert_eq!(hashes, [(1, crate::convenience::hash(&data[ROOM_LEN - 5..3 * ROOM_LEN - 5])), (0, crate::convenience::hash(&data[..5 * ROOM_LEN]))]);
}

/// `PipeSlot`s are reused however many Pipelines were alive at once and
/// across varying `Limits.rooms`, while every `PipeStorage` is freed when
/// the last of its Pipeline and surviving `Room`s drops (#427, #465).
#[test]
fn pipe_slots_are_reused_and_storages_freed_across_waves() {
    crate::initialize_multithreaded(None);
    let live_before = LIVE_STORAGES.load(Ordering::Relaxed);
    let wave = |rooms_count: usize, late_rooms: bool| {
        let limits = Limits { messages: 3, rooms: rooms_count };
        let mut pipes: Vec<Pipeline<u32>> = (0..40).map(|_| Pipeline::new(Mode::Plain, limits)).collect();
        let rooms: Vec<Room> = if late_rooms { pipes.iter_mut().map(|p| block_on(p.room())).collect() } else { Vec::new() };
        drop(pipes);
        if late_rooms {
            assert_eq!(LIVE_STORAGES.load(Ordering::Relaxed), live_before + 40, "late Rooms keep PipeStorages alive");
        }
        drop(rooms);
        assert_eq!(LIVE_STORAGES.load(Ordering::Relaxed), live_before, "every PipeStorage freed after wave");
    };
    let before = PIPE_SLOTS_MADE.load(Ordering::Relaxed);
    wave(5, false);
    assert_eq!(PIPE_SLOTS_MADE.load(Ordering::Relaxed) - before, 40, "one PipeSlot each, the first time");
    wave(2, false);
    wave(7, true);
    wave(1, true);
    assert_eq!(PIPE_SLOTS_MADE.load(Ordering::Relaxed) - before, 40, "zero new PipeSlots across varying Limits.rooms");
    let mut pipe = Pipeline::<u32>::new(Mode::Plain, Limits { messages: 3, rooms: 5 });
    let rooms: Vec<Room> = (0..4).map(|_| block_on(pipe.room())).collect();
    let mut seen: Vec<u32> = rooms.iter().map(|r| r.index).collect();
    seen.sort_unstable();
    seen.dedup();
    assert_eq!(seen.len(), 4);
}

#[test]
#[should_panic(expected = "Limits.rooms == 0")]
fn contract_room_with_zero_rooms_panics() {
    let mut pipe = Pipeline::<u32>::new(Mode::Plain, Limits { messages: 1, rooms: 0 });
    let _ = poll_once(pipe.room());
}

#[test]
fn a_wait_for_a_room_ends_when_another_thread_drops_one() {
    let mut pipe = Pipeline::<u32>::new(Mode::Plain, Limits { messages: 1, rooms: 1 });
    let held = block_on(pipe.room());
    let index = held.index;
    // Every Room is alive, and the wait is no deadlock: a Room is
    // Send, and whoever holds this one may drop it.
    assert!(poll_once(pipe.room()).is_pending());
    std::thread::spawn(move || drop(held)).join().unwrap();
    assert_eq!(block_on(pipe.room()).index, index);
}

#[test]
fn message_take_for_checks_pipeline_ownership_before_consuming() {
    let m = Message { pipeline_id: 11, slot: 3 };
    let err = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _ = m.take_for(99);
    }));
    assert!(err.is_err(), "take_for must panic on mismatched pipeline_id without double-panicking in Drop");
    let ok = Message { pipeline_id: 11, slot: 3 };
    assert_eq!(ok.take_for(11), 3);
}

/// A message of `p` ended and, for all `p` can see, still being
/// hashed: its slot.
fn message_in_flight(p: &mut Pipeline<u32>) -> usize {
    let s = block_on(p.message(7, None)).take_for(p.id) as usize;
    p.open_messages -= 1;
    p.slots[s].kind = SlotKind::WaitMulti { has_owner: false };
    p.storage().slot_done[s].store(false, Ordering::SeqCst);
    p.end_queue.push_back(s as u32);
    s
}

#[test]
fn every_pending_wait_registers_its_waker_even_during_block_on_spin() {
    struct Count(AtomicUsize);
    impl std::task::Wake for Count {
        fn wake(self: Arc<Self>) {
            self.0.fetch_add(1, Ordering::SeqCst);
        }
    }
    fn notify(p: &Pipeline<u32>) {
        p.storage().slot.get().waker.notify_after_seqcst();
    }
    let wakes = Arc::new(Count(AtomicUsize::new(0)));
    let other = Waker::from(Arc::clone(&wakes));
    let own_woken = || BLOCK_ON_PARK.with(|park| park.woken.swap(false, Ordering::SeqCst));

    let mut p = Pipeline::<u32>::new(Mode::Plain, Limits { messages: 1, rooms: 1 });
    let mut room = Some(block_on(p.room()));
    let s = message_in_flight(&mut p);
    block_on(core::future::poll_fn(|own| {
        assert!(in_block_on());
        // Even while block_on spins, every Pending poll registers its
        // waker so composed outer futures that gate child polls never lose
        // a wake.
        own_woken();
        assert!(p.poll_ready(own).is_pending());
        notify(&p);
        assert!(own_woken(), "ready() must register waker on first Pending poll");
        assert!(p.poll_message(own).is_pending());
        notify(&p);
        assert!(own_woken(), "message() must register waker on first Pending poll");
        assert!(p.poll_room(own).is_pending());
        notify(&p);
        assert!(own_woken(), "room() must register waker on first Pending poll");
        // Under another waker: also kept and woken.
        let mut cx = Context::from_waker(&other);
        assert!(p.poll_ready(&mut cx).is_pending());
        notify(&p);
        assert_eq!(wakes.0.load(Ordering::SeqCst), 1, "ready() kept no waker");
        assert!(p.poll_message(&mut cx).is_pending());
        notify(&p);
        assert_eq!(wakes.0.load(Ordering::SeqCst), 2, "message() kept no waker");
        assert!(p.poll_room(&mut cx).is_pending());
        // A Room's drop is the notice a wait for a Room has.
        drop(room.take());
        assert_eq!(wakes.0.load(Ordering::SeqCst), 3, "room() kept no waker");
        Poll::Ready(())
    }));
    // The hashing ends, and the Pipeline is as any other.
    p.storage().slot_done[s].store(true, Ordering::SeqCst);
    assert!(matches!(p.next_event(), Some(Event::Hashed { tag: 7, .. })));
}

/// A composed outer future under `block_on` that polls `room()` once during
/// spin and then waits on a producer flag (set right before dropping the
/// Room) must be woken when the Room drops rather than sleeping forever.
#[test]
fn composed_wait_under_block_on_receives_room_wake() {
    let mut p = Pipeline::<u32>::new(Mode::Plain, Limits { messages: 1, rooms: 1 });
    let room = block_on(p.room());
    let first_poll = Arc::new(AtomicBool::new(false));
    let first_poll_p = Arc::clone(&first_poll);
    let flag = Arc::new(AtomicBool::new(false));
    let flag_p = Arc::clone(&flag);
    let producer = std::thread::spawn(move || {
        while !first_poll_p.load(Ordering::Acquire) {
            std::thread::yield_now();
        }
        std::thread::sleep(5 * crate::lanes::SPIN_BEFORE_SLEEP);
        flag_p.store(true, Ordering::Release);
        drop(room);
    });
    let mut polled_child = false;
    let got = block_on(core::future::poll_fn(|cx| {
        if !polled_child {
            polled_child = true;
            assert!(p.poll_room(cx).is_pending());
            first_poll.store(true, Ordering::Release);
            return Poll::Pending;
        }
        if !flag.load(Ordering::Acquire) {
            return Poll::Pending;
        }
        p.poll_room(cx)
    }));
    producer.join().unwrap();
    drop(got);
}

#[test]
fn action_arg_roundtrips_every_field() {
    let cases = [
        ActionArg::Group { group: 0, custom_slot: 0 },
        ActionArg::Group { group: ActionArg::MAX_A, custom_slot: u32::MAX },
        ActionArg::RoomPiece { pnode: 7, exec: ActionExec::Default },
        ActionArg::RoomPiece { pnode: ActionArg::MAX_A, exec: ActionExec::Sme2Custom },
        ActionArg::Multi { slot: 12345, piece: 67890, exec: ActionExec::Default },
        ActionArg::Multi { slot: ActionArg::MAX_A, piece: MULTI_CUSTOM_BIT - 1, exec: ActionExec::Sme2Custom },
    ];
    for arg in cases {
        let encoded = arg.encode();
        assert_eq!(ActionArg::decode(encoded), arg);
    }
}

#[test]
#[should_panic(expected = "action index exceeds 29-bit field")]
fn action_arg_rejects_oversized_index() {
    let _ = ActionArg::Group { group: ActionArg::MAX_A + 1, custom_slot: 0 }.encode();
}

#[test]
#[should_panic(expected = "multi piece index overlaps custom flag")]
fn action_arg_rejects_piece_overlapping_custom_bit() {
    let _ = ActionArg::Multi { slot: 0, piece: MULTI_CUSTOM_BIT, exec: ActionExec::Default }.encode();
}

/// Dropping a cancelled `room()`, `message()`, or `ready()` future must
/// immediately release the installed Waker so no reference cycle lingers.
#[test]
fn cancelling_wait_future_releases_its_waker() {
    struct Track(AtomicUsize);
    impl std::task::Wake for Track {
        fn wake(self: Arc<Self>) {
            self.0.fetch_add(1, Ordering::SeqCst);
        }
    }
    let track = Arc::new(Track(AtomicUsize::new(0)));
    let waker = Waker::from(Arc::clone(&track));
    let mut cx = Context::from_waker(&waker);
    let mut p = Pipeline::<u32>::new(Mode::Plain, Limits { messages: 1, rooms: 1 });
    let room = block_on(p.room());
    {
        let mut fut = core::pin::pin!(p.room());
        assert!(fut.as_mut().poll(&mut cx).is_pending());
        assert_eq!(Arc::strong_count(&track), 3, "room(): track + waker + WakerSlot");
    }
    assert_eq!(Arc::strong_count(&track), 2, "dropping cancelled room() future must clear WakerSlot");
    // Now hold the single message slot in flight and cancel both message() and ready().
    let s = message_in_flight(&mut p);
    {
        let mut fut = core::pin::pin!(p.message(9, None));
        assert!(fut.as_mut().poll(&mut cx).is_pending());
        assert_eq!(Arc::strong_count(&track), 3, "message(): track + waker + WakerSlot");
    }
    assert_eq!(Arc::strong_count(&track), 2, "dropping cancelled message() future must clear WakerSlot");
    {
        let mut fut = core::pin::pin!(p.ready());
        assert!(fut.as_mut().poll(&mut cx).is_pending());
        assert_eq!(Arc::strong_count(&track), 3, "ready(): track + waker + WakerSlot");
    }
    assert_eq!(Arc::strong_count(&track), 2, "dropping cancelled ready() future must clear WakerSlot");
    p.storage().slot_done[s].store(true, Ordering::SeqCst);
    assert!(matches!(p.next_event(), Some(Event::Hashed { tag: 7, .. })));
    drop(room);
}

/// If dropping one unreaped owner panics during `Pipeline::drop`, all
/// remaining owners must still drop, `PipeStorage` must still be freed,
/// and `PipeSlot` must still return to `FREE_PIPE_SLOTS`.
#[test]
fn pipeline_drop_cleans_remaining_owners_and_storage_after_panicking_owner() {
    struct DropOwner {
        data: [u8; 8],
        drops: Arc<AtomicUsize>,
        panic_on_drop: bool,
    }
    impl AsRef<[u8]> for DropOwner {
        fn as_ref(&self) -> &[u8] {
            &self.data
        }
    }
    impl Drop for DropOwner {
        fn drop(&mut self) {
            self.drops.fetch_add(1, Ordering::SeqCst);
            if self.panic_on_drop {
                panic!("deliberate owner drop panic");
            }
        }
    }
    let drops = Arc::new(AtomicUsize::new(0));
    let live_before = LIVE_STORAGES.load(Ordering::Relaxed);
    let mut p = Pipeline::<u32, DropOwner>::new(Mode::Plain, Limits { messages: 2, rooms: 0 });
    let slot: *const PipeSlot = p.storage().slot.get();
    let m1 = block_on(p.message(1, None));
    let m2 = block_on(p.message(2, None));
    // Short messages stay buffered locally in open_group (not dispatched),
    // so Pipeline::drop drops them quietly without aborting.
    p.owned(m1, DropOwner { data: [1; 8], drops: Arc::clone(&drops), panic_on_drop: true });
    p.owned(m2, DropOwner { data: [2; 8], drops: Arc::clone(&drops), panic_on_drop: false });
    let res = std::panic::catch_unwind(core::panic::AssertUnwindSafe(move || drop(p)));
    assert!(res.is_err(), "first owner panic should unwind");
    assert_eq!(drops.load(Ordering::SeqCst), 2, "second owner must still be dropped on unwind");
    assert_eq!(LIVE_STORAGES.load(Ordering::Relaxed), live_before, "PipeStorage must be freed on unwind");
    let p2 = Pipeline::<u32>::new(Mode::Plain, Limits { messages: 2, rooms: 0 });
    assert_eq!(p2.storage().slot.get() as *const PipeSlot, slot, "PipeSlot must return to FREE_PIPE_SLOTS on unwind");
}

/// Polling a completed `Pipeline::message` future a second time panics
/// before popping another free slot.
#[test]
fn repolling_completed_message_future_panics_without_taking_slot() {
    let mut p = Pipeline::<u32>::new(Mode::Plain, Limits { messages: 2, rooms: 0 });
    let waker = Waker::noop();
    let mut cx = Context::from_waker(waker);
    let msg = {
        let mut fut = core::pin::pin!(p.message(42, None));
        let Poll::Ready(msg) = fut.as_mut().poll(&mut cx) else { panic!("first poll must succeed") };
        let res = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
            let _ = fut.as_mut().poll(&mut cx);
        }));
        assert!(res.is_err(), "repolling completed MessageFut must panic");
        msg
    };
    assert_eq!(p.open_messages, 1, "repoll must not consume a second slot");
    p.end(msg);
    block_on(p.ready());
    assert!(matches!(p.next_event(), Some(Event::Hashed { tag: 42, .. })));
}

/// Moving a `Pipeline` holding pending inline (`[u8; 64]`) owners by value
/// to another thread before publishing/reaping must preserve exact digests
/// and owners via the move-insensitive `RawSlots` backing.
#[test]
fn moving_pipeline_with_pending_inline_owners_across_threads() {
    let mut p = Pipeline::<u32, [u8; 64]>::new(Mode::Plain, Limits { messages: 4, rooms: 0 });
    for i in 0..4u32 {
        let m = block_on(p.message(i, None));
        p.owned(m, [i as u8 + 1; 64]);
    }
    let results = std::thread::spawn(move || {
        let mut out = Vec::new();
        while out.len() < 4 {
            if let Some(Event::Hashed { tag, hash, owner }) = p.next_event() {
                out.push((tag, hash, owner.unwrap()));
            } else {
                block_on(p.ready());
            }
        }
        out
    })
    .join()
    .unwrap();
    for (tag, hash, owner) in results {
        assert_eq!(owner, [tag as u8 + 1; 64]);
        assert_eq!(hash, crate::convenience::hash(&owner));
    }
}

#[test]
fn a_wake_is_kept_though_another_wait_takes_the_park_token() {
    let mut armed = false;
    let mut polls = 0;
    block_on(core::future::poll_fn(|cx| {
        if !armed {
            armed = true;
            cx.waker().wake_by_ref();
            return Poll::Pending;
        }
        if polls == 0 && BLOCK_ON_PARK.with(|park| park.woken.load(Ordering::SeqCst)) {
            return Poll::Pending;
        }
        // From here block_on has consumed the arming wake in its sleep
        // loop and now sleeps between polls.
        polls += 1;
        if polls == 1 {
            cx.waker().wake_by_ref();
            // A wait of the poll's own (a blocking receive, say) takes
            // the park token that wake left: this returns at once.
            std::thread::park();
            return Poll::Pending;
        }
        Poll::Ready(())
    }));
    assert_eq!(polls, 2);
}

#[test]
fn a_block_on_inside_a_poll_leaves_the_outer_one_its_wake() {
    let mut armed = false;
    let mut polls = 0;
    block_on(core::future::poll_fn(|cx| {
        if !armed {
            armed = true;
            cx.waker().wake_by_ref();
            return Poll::Pending;
        }
        if polls == 0 && BLOCK_ON_PARK.with(|park| park.woken.load(Ordering::SeqCst)) {
            return Poll::Pending;
        }
        polls += 1;
        if polls == 1 {
            // This future's wake comes, and then a block_on that
            // sleeps: the two share the thread's waker, and the inner
            // one takes the wake for its own.
            cx.waker().wake_by_ref();
            // The inner future is ready only once that wake is gone:
            // it stays pending until the inner block_on has slept on
            // it. (An inner one that only spun would leave the wake
            // where it was, and prove nothing of the giving back.)
            let woken = || BLOCK_ON_PARK.with(|park| park.woken.load(Ordering::SeqCst));
            assert!(woken());
            block_on(core::future::poll_fn(|_| if woken() { Poll::Pending } else { Poll::Ready(()) }));
            assert!(in_block_on(), "the outer block_on is still active");
            assert!(BLOCK_ON_PARK.with(|park| park.woken.load(Ordering::SeqCst)), "the inner block_on took the wake and left none");
            return Poll::Pending;
        }
        Poll::Ready(())
    }));
    assert_eq!(polls, 2);
}

/// A `block_on` inside a poll of one that sleeps between its polls
/// keeps a wait's waker from its first poll: the outer one sleeps on
/// it. Here the inner one's future polls the wait for a Room once and
/// gives the `Poll` back as its value, with the only Room out; the
/// notice a Room's return sends then wakes the thread.
#[test]
fn a_wait_polled_once_by_a_block_on_inside_a_sleeping_one_keeps_its_waker() {
    let own_woken = || BLOCK_ON_PARK.with(|park| park.woken.swap(false, Ordering::SeqCst));
    let mut p = Pipeline::<u32>::new(Mode::Plain, Limits { messages: 1, rooms: 1 });
    let room = block_on(p.room());
    let mut armed = false;
    let mut polls = 0;
    block_on(core::future::poll_fn(|cx| {
        if !armed {
            armed = true;
            cx.waker().wake_by_ref();
            return Poll::Pending;
        }
        if polls == 0 && BLOCK_ON_PARK.with(|park| park.woken.load(Ordering::SeqCst)) {
            return Poll::Pending;
        }
        // From here the outer block_on sleeps between polls.
        polls += 1;
        own_woken();
        let pending = block_on(core::future::poll_fn(|cx| Poll::Ready(p.poll_room(cx).is_pending())));
        assert!(pending, "the only Room is out");
        assert!(in_block_on(), "the outer block_on is still active");
        p.storage().slot.get().waker.notify_after_seqcst();
        assert!(own_woken(), "the wait kept no waker, and the outer block_on would sleep on");
        Poll::Ready(())
    }));
    assert_eq!(polls, 1);
    drop(room);
}

/// An owner whose `as_ref` panics is dropped and its slot aborted, keeping
/// the Pipeline usable.
#[test]
fn an_owner_whose_as_ref_panics_is_dropped() {
    struct Owner {
        _held: Arc<()>,
    }
    impl AsRef<[u8]> for Owner {
        fn as_ref(&self) -> &[u8] {
            panic!("an owner that cannot give its bytes")
        }
    }
    let held = Arc::new(());
    let mut p = Pipeline::<u32, Owner>::new(Mode::Plain, Limits { messages: 1, rooms: 0 });
    let message = block_on(p.message(7, None));
    let owner = Owner { _held: Arc::clone(&held) };
    let refused = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| p.owned(message, owner)));
    assert!(refused.is_err());
    assert_eq!(Arc::strong_count(&held), 1, "the owner was not dropped");
    drop(p);
    assert_eq!(Arc::strong_count(&held), 1);
}

#[test]
fn a_block_on_that_took_no_wake_leaves_the_outer_one_none() {
    // The outer block_on's poll runs one that is ready at once: it
    // took no wake, and notes none. (It noted one whenever it ended
    // inside another, and an outer future that runs a block_on in
    // each poll was then polled without end and never slept.)
    let mut armed = false;
    let mut polls = 0;
    block_on(core::future::poll_fn(|cx| {
        if !armed {
            armed = true;
            cx.waker().wake_by_ref();
            return Poll::Pending;
        }
        if polls == 0 && BLOCK_ON_PARK.with(|park| park.woken.load(Ordering::SeqCst)) {
            return Poll::Pending;
        }
        polls += 1;
        block_on(async {});
        assert!(in_block_on(), "the outer block_on is still active");
        if polls == 1 {
            assert!(!BLOCK_ON_PARK.with(|park| park.woken.load(Ordering::SeqCst)), "a block_on that took no wake noted one");
            // This future's one wake: its next poll is its last.
            cx.waker().wake_by_ref();
            return Poll::Pending;
        }
        Poll::Ready(())
    }));
    assert_eq!(polls, 2);
}

#[test]
#[should_panic(expected = "no ended messages are in flight")]
fn contract_ready_with_nothing_ended_panics() {
    let mut pipe = Pipeline::<u32>::new(Mode::Plain, Limits { messages: 2, rooms: 0 });
    block_on(async {
        let _open = pipe.message(1, None).await;
        pipe.ready().await;
    });
}

#[test]
#[should_panic(expected = "every commit to a message but its last is a whole room")]
fn contract_commit_after_partial_room_panics() {
    let mut pipe: Pipeline<_> = Pipeline::new(Mode::Plain, Limits { messages: 1, rooms: 2 });
    block_on(async {
        let mut m = pipe.message(1, None).await;
        let mut r = pipe.room().await;
        pipe.commit(&mut m, &mut r, 64);
        pipe.commit(&mut m, &mut r, 64);
    });
}

#[test]
#[should_panic(expected = "commit wrote 65537 bytes into a Room with 65536 left")]
fn contract_commit_past_room_len_panics() {
    let mut pipe: Pipeline<_> = Pipeline::new(Mode::Plain, Limits { messages: 1, rooms: 1 });
    block_on(async {
        let mut m = pipe.message(1, None).await;
        let mut r = pipe.room().await;
        pipe.commit(&mut m, &mut r, ROOM_LEN + 1);
    });
}

#[test]
#[should_panic(expected = "bytes given two ways")]
fn contract_bytes_given_two_ways_panics() {
    let mut pipe = Pipeline::<u32, Vec<u8>>::new(Mode::Plain, Limits { messages: 1, rooms: 1 });
    block_on(async {
        let mut m = pipe.message(1, None).await;
        let mut r = pipe.room().await;
        pipe.commit(&mut m, &mut r, 10);
        pipe.owned(m, vec![1, 2, 3]);
    });
}

#[test]
#[should_panic(expected = "Message belongs to a different Pipeline")]
fn contract_foreign_message_panics() {
    let mut p1 = Pipeline::<u32>::new(Mode::Plain, Limits { messages: 1, rooms: 0 });
    let mut p2 = Pipeline::<u32>::new(Mode::Plain, Limits { messages: 1, rooms: 0 });
    let m1 = block_on(p1.message(1, None));
    p2.end(m1);
}

#[test]
#[should_panic(expected = "Room belongs to a different Pipeline")]
fn contract_foreign_room_panics() {
    let mut p1 = Pipeline::<u32>::new(Mode::Plain, Limits { messages: 1, rooms: 1 });
    let mut p2 = Pipeline::<u32>::new(Mode::Plain, Limits { messages: 1, rooms: 1 });
    let mut m1 = block_on(p1.message(1, None));
    let mut r2 = block_on(p2.room());
    p1.commit(&mut m1, &mut r2, 0);
}

#[test]
#[should_panic(expected = "Message was dropped without end, abort, owned, lent, or batch")]
fn contract_dropped_unfinished_message_panics() {
    let mut p = Pipeline::<u32>::new(Mode::Plain, Limits { messages: 1, rooms: 0 });
    let _m = block_on(p.message(1, None));
}

#[test]
#[cfg(unix)]
fn active_loan_drop_and_active_pipeline_drop_abort_the_process() {
    use std::os::unix::process::ExitStatusExt as _;
    const ENV: &str = "BLAKE3_PIPELINE_ABORT_CASE";
    if let Ok(which) = std::env::var(ENV) {
        // Each case aborts on purpose: keep the kernel's crash
        // handler (Ubuntu's apport: 1 s of D-Bus timeout a child,
        // serialized across shards) from inspecting a deliberate
        // SIGABRT under the mutation profile's 15 s clock.
        #[cfg(target_os = "linux")]
        {
            // Sound: PR_SET_DUMPABLE(0) affects only this child process.
            let rc = unsafe { libc::prctl(libc::PR_SET_DUMPABLE, 0 as libc::c_ulong, 0 as libc::c_ulong, 0 as libc::c_ulong, 0 as libc::c_ulong) };
            assert_eq!(rc, 0, "prctl(PR_SET_DUMPABLE, 0) failed");
        }
        match which.as_str() {
            "lent" => {
                let mut p = Pipeline::<u32>::new(Mode::Plain, Limits { messages: 1, rooms: 0 });
                let m = block_on(p.message(1, None));
                let data = [1u8; 8];
                // Buffered locally in open_group (not dispatched); dropping
                // Lent before hashing completes must abort the process.
                let guard = unsafe { p.lent(m, &data) };
                core::mem::forget(p);
                drop(guard);
            }
            "lent_after_pipeline_drop" => {
                let mut p = Pipeline::<u32>::new(Mode::Plain, Limits { messages: 1, rooms: 0 });
                let m = block_on(p.message(1, None));
                let data = [1u8; 8];
                // Buffered locally in open_group (not dispatched); even
                // after Pipeline::drop frees PipeStorage, Lent still reads
                // its completion line on the retained PipeSlot and aborts
                // on drop because that epoch was never completed.
                let guard = unsafe { p.lent(m, &data) };
                drop(p);
                drop(guard);
            }
            "pipeline" => {
                let mut p = Pipeline::<u32>::new(Mode::Plain, Limits { messages: 1, rooms: 0 });
                p.assigned_group_epoch[0] = u64::MAX;
                drop(p);
            }
            "pipeline_multi" => {
                let mut p = Pipeline::<u32>::new(Mode::Plain, Limits { messages: 1, rooms: 0 });
                p.slots[0].kind = SlotKind::WaitMulti { has_owner: false };
                p.storage().slot_done[0].store(false, Ordering::SeqCst);
                drop(p);
            }
            "pipeline_piece" => {
                let p = Pipeline::<u32>::new(Mode::Plain, Limits { messages: 1, rooms: 1 });
                p.storage().pieces[0].done.store(false, Ordering::SeqCst);
                drop(p);
            }
            "pipeline_batch" => {
                let mut p = Pipeline::<u32>::new(Mode::Plain, Limits { messages: 1, rooms: 0 });
                p.slots[0].kind = SlotKind::WaitBatch { group: NONE, epoch: 0 };
                p.storage().slot_done[0].store(false, Ordering::SeqCst);
                drop(p);
            }
            "abort_on_unwind" => {
                crate::lanes::drop_abort_on_unwind_for_test();
            }
            "worker_start" => {
                crate::lanes::fail_worker_start_for_test();
            }
            // A waker that panics ends the process, on the owner's
            // thread too: an abort of a short message frees its room
            // and wakes the wait before the call has returned.
            "waker_panics" => {
                struct Panics;
                impl std::task::Wake for Panics {
                    fn wake(self: Arc<Self>) {
                        panic!("this waker panics");
                    }
                }
                let mut p = Pipeline::<u32>::new(Mode::Plain, Limits { messages: 2, rooms: 1 });
                let mut message = block_on(p.message(1, None));
                let mut room = block_on(p.room());
                p.commit(&mut message, &mut room, 3);
                drop(room);
                let _other = message_in_flight(&mut p);
                let waker = Waker::from(Arc::new(Panics));
                assert!(p.poll_ready(&mut Context::from_waker(&waker)).is_pending());
                let _ = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| p.abort(message)));
                // Not reached: the panic did not unwind into the catch.
                std::process::exit(0);
            }
            // The stop takes no lock: this thread holds stderr's and
            // waits for the one that stops.
            "lent_stderr_locked" => {
                let _held = std::io::stderr().lock();
                let breach = || {
                    let mut p = Pipeline::<u32>::new(Mode::Plain, Limits { messages: 1, rooms: 0 });
                    let m = block_on(p.message(1, None));
                    let data = [1u8; 8];
                    let guard = unsafe { p.lent(m, &data) };
                    core::mem::forget(p);
                    drop(guard);
                };
                std::thread::spawn(breach).join().unwrap();
            }
            // The stop does not wait for its words: stderr is a full
            // blocking pipe here, and a blocking write would never return.
            "lent_stderr_full" => {
                crate::lanes::fill_stderr_for_test();
                let mut p = Pipeline::<u32>::new(Mode::Plain, Limits { messages: 1, rooms: 0 });
                let m = block_on(p.message(1, None));
                let data = [1u8; 8];
                let guard = unsafe { p.lent(m, &data) };
                core::mem::forget(p);
                drop(guard);
            }
            // Write a diagnostic line first, then trigger a stop: a regular
            // file stderr (2>log or 2>>log) must keep earlier lines intact
            // and append the stop message at the current offset/end.
            "lent_stderr_after_line" => {
                use std::io::Write as _;
                let mut err = std::io::stderr();
                err.write_all(b"EARLIER-DIAGNOSTIC-LINE\n").unwrap();
                err.flush().unwrap();
                let mut p = Pipeline::<u32>::new(Mode::Plain, Limits { messages: 1, rooms: 0 });
                let m = block_on(p.message(1, None));
                let data = [1u8; 8];
                let guard = unsafe { p.lent(m, &data) };
                core::mem::forget(p);
                drop(guard);
            }
            // Restore default unblocked SIGPIPE (as in a C host or CLI) with
            // stderr on a pipe whose read end is closed: fail-stop must still
            // end in SIGABRT (6), never SIGPIPE (13).
            "lent_stderr_broken_pipe" => {
                unsafe {
                    let _ = libc::signal(libc::SIGPIPE, libc::SIG_DFL);
                    let mut set: libc::sigset_t = core::mem::zeroed();
                    let _ = libc::sigemptyset(&mut set);
                    let _ = libc::sigaddset(&mut set, libc::SIGPIPE);
                    let _ = libc::pthread_sigmask(libc::SIG_UNBLOCK, &set, core::ptr::null_mut());
                }
                let mut p = Pipeline::<u32>::new(Mode::Plain, Limits { messages: 1, rooms: 0 });
                let m = block_on(p.message(1, None));
                let data = [1u8; 8];
                let guard = unsafe { p.lent(m, &data) };
                core::mem::forget(p);
                drop(guard);
            }
            // The stop does not wait for its words: stderr is a full
            // blocking pipe here, and a blocking write would never return.
            "worker_start_stderr_full" => {
                crate::lanes::fill_stderr_for_test();
                crate::lanes::fail_worker_start_for_test();
            }
            _ => unreachable!(),
        }
        std::process::exit(0);
    }

    for (case, needle) in [
        ("lent", "Lent guard was dropped before its message finished"),
        ("lent_after_pipeline_drop", "Lent guard was dropped before its message finished"),
        ("lent_stderr_locked", "Lent guard was dropped before its message finished"),
        ("lent_stderr_full", ""),
        ("waker_panics", "this waker panics"),
        ("pipeline", "Pipeline dropped while worker tasks are still in flight"),
        ("pipeline_multi", "Pipeline dropped while worker tasks are still in flight"),
        ("pipeline_piece", "Pipeline dropped while worker tasks are still in flight"),
        ("pipeline_batch", "Pipeline dropped while worker tasks are still in flight"),
        ("abort_on_unwind", ""),
        ("worker_start", "BLAKE3: start a worker thread"),
        ("worker_start_stderr_full", ""),
    ] {
        let out = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "pipeline::test::active_loan_drop_and_active_pipeline_drop_abort_the_process", "--nocapture"])
            .env(ENV, case)
            .output()
            .unwrap();
        assert_eq!(out.status.signal(), Some(6), "case {case} must SIGABRT: {:?}", out.status);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains(needle), "case {case} stderr: {stderr}");
    }

    // Verify fail-stop on redirected regular files (2>>log, 2>log, and a
    // mid-file seek offset), a broken anonymous pipe under default unblocked
    // SIGPIPE, and a Unix socketpair, using a private 0o700 temporary
    // directory with exclusively created files and RAII cleanup.
    let tmp = crate::lanes::TempDir::new("stop");
    let tmp_dir_path = tmp.path().to_path_buf();
    {
        use std::io::{Read as _, Seek as _, SeekFrom, Write as _};
        let (append_path, mut init) = tmp.create_exclusive("append.log");
        let prior = "PRIOR-RUN-LINE-1\nPRIOR-RUN-LINE-2\n";
        init.write_all(prior.as_bytes()).unwrap();
        drop(init);
        let append_file = std::fs::OpenOptions::new().append(true).open(&append_path).unwrap();
        let status = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "pipeline::test::active_loan_drop_and_active_pipeline_drop_abort_the_process", "--nocapture"])
            .env(ENV, "lent")
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::from(append_file))
            .status()
            .unwrap();
        assert_eq!(status.signal(), Some(6), "append-file stop must SIGABRT: {status:?}");
        let append_body = std::fs::read_to_string(&append_path).unwrap();
        assert!(append_body.starts_with(prior), "append-file stop overwrote prior log: {append_body:?}");
        assert!(append_body.contains("Lent guard was dropped before its message finished"), "append-file stop missing reason: {append_body:?}");

        let (trunc_path, trunc_file) = tmp.create_exclusive("trunc.log");
        let status = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "pipeline::test::active_loan_drop_and_active_pipeline_drop_abort_the_process", "--nocapture"])
            .env(ENV, "lent_stderr_after_line")
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::from(trunc_file))
            .status()
            .unwrap();
        assert_eq!(status.signal(), Some(6), "trunc-file stop must SIGABRT: {status:?}");
        let trunc_body = std::fs::read_to_string(&trunc_path).unwrap();
        assert!(trunc_body.starts_with("EARLIER-DIAGNOSTIC-LINE\n"), "trunc-file stop overwrote earlier line: {trunc_body:?}");
        assert!(trunc_body.contains("Lent guard was dropped before its message finished"), "trunc-file stop missing reason: {trunc_body:?}");

        // Mid-file seek offset on a regular file (NOT at EOF and NOT O_APPEND):
        // fail-stop must write at the current offset rather than offset 0 or EOF.
        let (_mid_path, mut mid_file) = tmp.create_exclusive("mid.log");
        let header = b"HEADER-LINE\n";
        let padding = vec![b'X'; 256];
        mid_file.write_all(header).unwrap();
        mid_file.write_all(&padding).unwrap();
        mid_file.seek(SeekFrom::Start(header.len() as u64)).unwrap();
        let mid_child = mid_file.try_clone().unwrap();
        let status = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "pipeline::test::active_loan_drop_and_active_pipeline_drop_abort_the_process", "--nocapture"])
            .env(ENV, "lent")
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::from(mid_child))
            .status()
            .unwrap();
        assert_eq!(status.signal(), Some(6), "mid-offset stop must SIGABRT: {status:?}");
        mid_file.seek(SeekFrom::Start(0)).unwrap();
        let mut mid_body = String::new();
        mid_file.read_to_string(&mut mid_body).unwrap();
        assert!(mid_body.starts_with("HEADER-LINE\nblake3-servil: "), "mid-offset stop did not write at seek offset: {mid_body:?}");
        assert!(mid_body.contains("Lent guard was dropped before its message finished"), "mid-offset stop missing reason: {mid_body:?}");
        assert!(mid_body.ends_with("XXXX"), "mid-offset stop truncated or appended past suffix: {mid_body:?}");
    }
    drop(tmp);
    assert!(!tmp_dir_path.exists(), "TempDir::drop must remove {tmp_dir_path:?}");

    // Broken anonymous pipe with default SIGPIPE must exit with SIGABRT (6),
    // never SIGPIPE (13).
    {
        use std::os::fd::FromRawFd as _;
        let mut pipe_fds = [0i32; 2];
        assert_eq!(unsafe { libc::pipe(pipe_fds.as_mut_ptr()) }, 0);
        unsafe { libc::close(pipe_fds[0]) };
        let broken_writer = unsafe { std::fs::File::from_raw_fd(pipe_fds[1]) };
        let status = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "pipeline::test::active_loan_drop_and_active_pipeline_drop_abort_the_process", "--nocapture"])
            .env(ENV, "lent_stderr_broken_pipe")
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::from(broken_writer))
            .status()
            .unwrap();
        assert_eq!(status.signal(), Some(6), "broken-pipe stop with SIG_DFL SIGPIPE must SIGABRT, not SIGPIPE: {status:?}");
    }

    // Unix socketpair stderr delivers the message and exits with SIGABRT.
    {
        use std::io::Read as _;
        use std::os::fd::FromRawFd as _;
        let mut sock_fds = [0i32; 2];
        assert_eq!(unsafe { libc::socketpair(libc::AF_UNIX, libc::SOCK_STREAM, 0, sock_fds.as_mut_ptr()) }, 0);
        let mut reader = unsafe { std::fs::File::from_raw_fd(sock_fds[0]) };
        let writer = unsafe { std::fs::File::from_raw_fd(sock_fds[1]) };
        let status = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "pipeline::test::active_loan_drop_and_active_pipeline_drop_abort_the_process", "--nocapture"])
            .env(ENV, "lent")
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::from(writer))
            .status()
            .unwrap();
        assert_eq!(status.signal(), Some(6), "socketpair stop must SIGABRT: {status:?}");
        let mut msg = String::new();
        let _ = reader.read_to_string(&mut msg);
        assert!(msg.contains("Lent guard was dropped before its message finished"), "socketpair stop missing reason: {msg:?}");
    }
}

#[test]
#[cfg(target_os = "windows")]
fn active_loan_drop_aborts_on_windows() {
    const ENV: &str = "BLAKE3_PIPELINE_WIN_ABORT_CASE";
    if std::env::var_os(ENV).is_some() {
        let mut p = Pipeline::<u32>::new(Mode::Plain, Limits { messages: 1, rooms: 0 });
        let m = block_on(p.message(1, None));
        let data = [1u8; 8];
        let guard = unsafe { p.lent(m, &data) };
        core::mem::forget(p);
        drop(guard);
        std::process::exit(0);
    }
    let out = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "pipeline::test::active_loan_drop_aborts_on_windows", "--nocapture"])
        .env(ENV, "lent")
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::piped())
        .output()
        .expect("spawn child");
    assert_eq!(out.status.code(), Some(0xC000_0409u32 as i32), "expected Windows fail-fast exit code: {:?}", out.status);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("Lent guard was dropped before its message finished"), "missing reason on stderr: {stderr:?}");
}

/// A stop says why where a person reads it: on a terminal, via the shared
/// `self_test::fail_stop_bytes` fail-stop path.
#[test]
#[cfg(any(target_os = "linux", target_os = "macos"))]
fn a_stop_says_why_on_a_terminal() {
    use std::io::{Read as _, Write as _};
    use std::os::fd::FromRawFd as _;
    use std::os::unix::fs::OpenOptionsExt as _;
    use std::os::unix::process::ExitStatusExt as _;
    unsafe extern "C" {
        fn posix_openpt(flags: i32) -> i32;
        fn grantpt(fd: i32) -> i32;
        fn unlockpt(fd: i32) -> i32;
        fn ptsname(fd: i32) -> *const core::ffi::c_char;
    }
    const O_RDWR: i32 = 2;
    #[cfg(target_os = "linux")]
    const O_NOCTTY: i32 = 0o400;
    #[cfg(target_os = "macos")]
    const O_NOCTTY: i32 = 0x20000;
    // Sound: the descriptor posix_openpt returns is this function's
    // own, and ptsname's string is copied before any call that could
    // write over it.
    let (mut ours, name) = unsafe {
        let fd = posix_openpt(O_RDWR | O_NOCTTY);
        assert!(fd >= 0, "this test needs a pseudo-terminal: {}", std::io::Error::last_os_error());
        assert_eq!((grantpt(fd), unlockpt(fd)), (0, 0), "{}", std::io::Error::last_os_error());
        let name = ptsname(fd);
        assert!(!name.is_null(), "{}", std::io::Error::last_os_error());
        (std::fs::File::from_raw_fd(fd), core::ffi::CStr::from_ptr(name).to_str().unwrap().to_owned())
    };
    // The terminal as a program has it: the child's descriptor 2. It
    // stays open here until the words are read: a terminal that
    // nobody has open any more may drop what was written to it.
    let mut terminal = std::fs::OpenOptions::new().read(true).write(true).custom_flags(O_NOCTTY).open(&name).unwrap();
    let status = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "pipeline::test::active_loan_drop_and_active_pipeline_drop_abort_the_process", "--nocapture"])
        .env("BLAKE3_PIPELINE_ABORT_CASE", "worker_start")
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::null())
        .stderr(terminal.try_clone().unwrap())
        .status()
        .unwrap();
    assert_eq!(status.signal(), Some(6), "{status:?}");
    // A mark after whatever the child said, so that the reading ends.
    terminal.write_all(b"\nTHE END\n").unwrap();
    let mut said = Vec::new();
    let mut some = [0u8; 256];
    while !said.windows(7).any(|bytes| bytes == b"THE END") {
        let count = ours.read(&mut some).unwrap();
        assert_ne!(count, 0, "the terminal closed");
        said.extend_from_slice(&some[..count]);
    }
    let said = String::from_utf8_lossy(&said);
    assert!(said.contains("BLAKE3: start a worker thread"), "the terminal got {said:?}");
}

#[test]
fn unit_ring_pack_rooms_and_thread_park_primitives() {
    let arc = Arc::new(());
    {
        let mut ring = EventRing::new(3);
        assert!(ring.is_empty() && ring.len() == 0 && ring.pop_front().is_none());
        ring.push_back((10, Arc::clone(&arc)));
        ring.push_back((20, Arc::clone(&arc)));
        assert_eq!(ring.len(), 2);
        assert_eq!(ring.pop_front().unwrap().0, 10);
        ring.push_back((30, Arc::clone(&arc)));
        ring.push_back((40, Arc::clone(&arc)));
        assert_eq!(ring.pop_front().unwrap().0, 20);
        assert_eq!(Arc::strong_count(&arc), 3);
    }
    assert_eq!(Arc::strong_count(&arc), 1, "EventRing::drop must drop remaining elements");

    for arg in [
        ActionArg::Group { group: 0x1234_5678, custom_slot: 0x9abc_def0 },
        ActionArg::RoomPiece { pnode: 0x1234_5678, exec: ActionExec::Custom },
        ActionArg::RoomPiece { pnode: 0x1234_5678, exec: ActionExec::Sme2Default },
        ActionArg::Multi { slot: 0x1234_5678, piece: 0x1abc_def0, exec: ActionExec::Sme2Custom },
        ActionArg::Multi { slot: 0x1234_5678, piece: 0x1abc_def0, exec: ActionExec::Default },
    ] {
        let raw = arg.encode();
        assert_eq!(ActionArg::decode(raw), arg);
    }

    let rooms = Rooms::new(2);
    rooms.init_taken(0);
    assert!(!rooms.release_n(0, 5));
    assert!(rooms.release_n(0, ROOM_CREDITS - 5));

    let tp = Arc::new(ThreadPark { thread: std::thread::current(), woken: AtomicBool::new(false) });
    std::thread::park_timeout(std::time::Duration::ZERO);
    std::task::Wake::wake_by_ref(&tp);
    assert!(tp.woken.swap(false, Ordering::SeqCst), "a wake is remembered");
    let t0 = std::time::Instant::now();
    std::thread::park_timeout(std::time::Duration::from_millis(200));
    assert!(t0.elapsed() < std::time::Duration::from_millis(150));

    std::thread::park_timeout(std::time::Duration::ZERO);
    std::task::Wake::wake(Arc::clone(&tp));
    assert!(tp.woken.load(Ordering::SeqCst), "a wake is remembered");
    let t1 = std::time::Instant::now();
    std::thread::park_timeout(std::time::Duration::from_millis(200));
    assert!(t1.elapsed() < std::time::Duration::from_millis(150));
}

#[test]
fn unit_internal_capacities_group_thresholds_aborts_and_drop_cleanup() {
    crate::initialize_multithreaded(None);
    let has_workers = crate::lanes::pool_has_workers();

    let live_before = LIVE_STORAGES.load(Ordering::Relaxed);
    let p_small = Pipeline::<usize>::new(Mode::Plain, Limits { messages: 2, rooms: 1 });
    assert_eq!(p_small.free_pieces.capacity(), 1 + 2 + 1);
    assert_eq!(p_small.group_count, 4);
    assert_eq!(slot_tier(1024), 0);
    assert_eq!(slot_tier(2048), 1);
    assert_eq!(slot_tier(16384), 4);
    assert_eq!(slot_tier(32768), 5);
    assert_eq!(p_small.storage().slot.get().source.actions_len(), if has_workers { 1024 } else { 0 });
    assert_eq!(p_small.storage().slot.get().loan_completed.len(), 1024 / MAX_SLOT_PIECES);
    assert_eq!(p_small.storage().slot.get().group_completed.len(), 16);
    let slot_small = p_small.storage().slot.get() as *const PipeSlot as usize;

    // Per-tier exact-hit and best-fit fallback across TWO eligible larger
    // tiers (2,048 and 16,384): distinguishes `min` from `max`/first-fit
    // and proves fallback picks the smallest larger free tier.
    let p_mid = Pipeline::<usize>::new(Mode::Plain, Limits { messages: 17, rooms: 0 });
    assert_eq!(p_mid.free_pieces.capacity(), 0, "roomless Pipeline allocates zero PieceNodes");
    assert_eq!(p_mid.local_free_rooms.capacity(), 0, "roomless Pipeline allocates zero local_free_rooms");
    assert!(p_mid.storage().pieces.is_empty(), "roomless PipeStorage has zero PieceNodes");
    assert_eq!(p_mid.storage().slot.get().source.actions_len(), if has_workers { 2048 } else { 0 });
    assert_eq!(p_mid.storage().slot.get().loan_completed.len(), 2048 / MAX_SLOT_PIECES);
    let slot_mid = p_mid.storage().slot.get() as *const PipeSlot as usize;
    let p_big = Pipeline::<usize>::new(Mode::Plain, Limits { messages: 200, rooms: 1 });
    assert_eq!(p_big.storage().slot.get().source.actions_len(), if has_workers { 16384 } else { 0 });
    assert_eq!(p_big.storage().slot.get().loan_completed.len(), 16384 / MAX_SLOT_PIECES);
    let slot_big = p_big.storage().slot.get() as *const PipeSlot as usize;
    assert_ne!(slot_big, slot_small);
    assert_ne!(slot_mid, slot_small);
    assert_ne!(slot_big, slot_mid);
    drop(p_big);
    drop(p_mid);
    drop(p_small);
    let slots_before_reuse = PIPE_SLOTS_MADE.load(Ordering::Relaxed);
    let p_best_fit = Pipeline::<usize>::new(Mode::Plain, Limits { messages: 2, rooms: 2 });
    assert_eq!(p_best_fit.storage().slot.get() as *const PipeSlot as usize, slot_small, "exact tier 1024 picked even when larger tiers exist");
    // With 1,024 held and BOTH 2,048 and 16,384 free, a 1,024 fallback
    // request must pick 2,048 (smallest sufficient tier), leaving 16,384
    // free for the concurrent 16,384 request with zero new allocations.
    let p_fallback = Pipeline::<usize>::new(Mode::Plain, Limits { messages: 2, rooms: 1 });
    assert_eq!(
        p_fallback.storage().slot.get() as *const PipeSlot as usize,
        slot_mid,
        "best-fit fallback picks 2,048 over 16,384 when exact 1,024 tier is absent"
    );
    let p_exact_big = Pipeline::<usize>::new(Mode::Plain, Limits { messages: 248, rooms: 15 });
    assert_eq!(p_exact_big.storage().slot.get() as *const PipeSlot as usize, slot_big, "exact tier match reuses 16,384 PipeSlot");
    assert_eq!(PIPE_SLOTS_MADE.load(Ordering::Relaxed), slots_before_reuse, "no extra PipeSlot allocated across exact + best-fit fallback");
    drop(p_exact_big);
    drop(p_fallback);
    // Free slots are 2,048 and 16,384; requesting past 16,384 must NOT take either
    // (for multi-worker pools `(248, 16)` crosses 16,384 via rooms; for 1-thread
    // pools `(257, 0)` crosses 256 messages = 16,384).
    let too_big_limits = if has_workers { Limits { messages: 248, rooms: 16 } } else { Limits { messages: 257, rooms: 0 } };
    let p_too_big = Pipeline::<usize>::new(Mode::Plain, too_big_limits);
    assert_eq!(p_too_big.storage().slot.get().source.actions_len(), if has_workers { 32768 } else { 0 });
    assert_eq!(p_too_big.storage().slot.get().loan_completed.len(), 32768 / MAX_SLOT_PIECES);
    assert_ne!(p_too_big.storage().slot.get() as *const PipeSlot as usize, slot_big, "off-by-one larger request must not take 16384 slot");
    drop((p_too_big, p_best_fit));
    assert_eq!(LIVE_STORAGES.load(Ordering::Relaxed), live_before);

    // Surviving Room keeps its PipeStorage alive until the Room drops,
    // while PipeSlot is returned immediately on Pipeline::drop.
    let mut p_held = Pipeline::<usize>::new(Mode::Plain, Limits { messages: 2, rooms: 3 });
    let held_room = block_on(p_held.room());
    drop(p_held);
    assert_eq!(LIVE_STORAGES.load(Ordering::Relaxed), live_before + 1);
    drop(held_room);
    assert_eq!(LIVE_STORAGES.load(Ordering::Relaxed), live_before);

    let mut pipe: Pipeline<_> = Pipeline::new(Mode::Plain, Limits { messages: 4, rooms: 2 });
    block_on(async {
        let mut m1 = pipe.message(1usize, None).await;
        let mut r0 = pipe.room().await;
        pipe.commit(&mut m1, &mut r0, ROOM_LEN);
        assert_eq!(r0.len(), 0);
        assert_eq!(r0.bytes_mut().len(), 0);
        drop(r0);

        let mut r1 = pipe.room().await;
        r1.bytes_mut()[..100].fill(0x55);
        pipe.commit(&mut m1, &mut r1, 100);
        assert_eq!(r1.len(), ROOM_LEN - 128);
        assert_eq!(r1.bytes_mut().len(), ROOM_LEN - 128);

        let mut m2 = pipe.message(2usize, None).await;
        r1.bytes_mut()[..50].fill(0x77);
        pipe.commit(&mut m2, &mut r1, 50);
        assert_eq!(r1.bytes_mut().len(), ROOM_LEN - 192);
        drop(r1);
        pipe.end(m1);
        pipe.end(m2);
    });
    let evs = drain_all(&mut pipe, 2);
    let mut expected_m1 = vec![0u8; ROOM_LEN];
    expected_m1.extend_from_slice(&[0x55; 100]);
    match &evs[0] {
        Event::Hashed { hash, .. } => assert_eq!(*hash, convenience::hash(&expected_m1)),
        _ => panic!("expected Hashed"),
    }
    match &evs[1] {
        Event::Hashed { hash, .. } => assert_eq!(*hash, convenience::hash(&[0x77; 50])),
        _ => panic!("expected Hashed"),
    }

    let mut p1: Pipeline<_> = Pipeline::new(Mode::Plain, Limits { messages: 1, rooms: 0 });
    let m_empty = block_on(p1.message(10usize, None));
    p1.abort(m_empty);
    assert!(matches!(p1.next_event(), Some(Event::Aborted { tag: 10, owner: None })));
    let m_batch = block_on(p1.message(11usize, None));
    p1.batch(m_batch, OwnedBatch::new(64, 2), vec![[0u8; 32]; 2].into_boxed_slice());
    block_on(p1.ready());
    assert!(matches!(p1.next_event(), Some(Event::Batch { tag: 11, .. })));
    let m_after_batch = block_on(p1.message(12usize, None));
    p1.end(m_after_batch);
    assert!(matches!(p1.next_event(), Some(Event::Hashed { tag: 12, .. })));

    let mut p_flush: Pipeline<_> = Pipeline::new(Mode::Plain, Limits { messages: 3, rooms: 1 });
    block_on(async {
        let mut ma = p_flush.message(1usize, None).await;
        let mut mb = p_flush.message(2usize, None).await;
        let mut r = p_flush.room().await;
        r.bytes_mut()[..CHUNK_LEN].fill(0xAA);
        p_flush.commit(&mut ma, &mut r, CHUNK_LEN);
        r.bytes_mut()[..64].fill(0xBB);
        p_flush.commit(&mut mb, &mut r, 64);
        drop(r);
        let r_reclaimed = p_flush.room().await;
        drop(r_reclaimed);
        p_flush.end(ma);
        p_flush.abort(mb);
    });
    let fevs = drain_all(&mut p_flush, 2);
    match &fevs[0] {
        Event::Hashed { tag: 1, hash, .. } => assert_eq!(*hash, convenience::hash(&[0xAA; CHUNK_LEN])),
        _ => panic!("expected ma Hashed"),
    }
    assert!(matches!(fevs[1], Event::Aborted { tag: 2, owner: None }));

    let mut p_thresh = Pipeline::<usize, Vec<u8>>::new(Mode::Plain, Limits { messages: 128, rooms: 0 });
    let m_sub = block_on(p_thresh.message(0, None));
    p_thresh.owned(m_sub, vec![1u8; TASK_LEN / 4 - 1]);
    assert!(p_thresh.open_group.is_some());
    assert!(p_thresh.front_uses_open_group());
    let m_tip = block_on(p_thresh.message(1, None));
    p_thresh.owned(m_tip, vec![2u8; 1]);
    assert!(p_thresh.open_group.is_none());
    let m_next = block_on(p_thresh.message(2, None));
    p_thresh.owned(m_next, vec![3u8; 64]);
    assert!(p_thresh.open_group.is_some());
    assert!(!p_thresh.front_uses_open_group());
    let _ = drain_all(&mut p_thresh, 3);

    let mut p_bound = Pipeline::<usize, Vec<u8>>::new(Mode::Plain, Limits { messages: 8, rooms: 0 });
    let mb1 = block_on(p_bound.message(0, None));
    p_bound.batch(mb1, OwnedBatch::new(1024, 63), vec![[0u8; 32]; 63].into_boxed_slice());
    assert!(p_bound.open_group.is_some());
    let mb2 = block_on(p_bound.message(1, None));
    p_bound.batch(mb2, OwnedBatch::new(1024, 1), vec![[0u8; 32]; 1].into_boxed_slice());
    assert!(p_bound.open_group.is_none());
    let mb3 = block_on(p_bound.message(2, None));
    p_bound.batch(mb3, OwnedBatch::new(1024, 64), vec![[0u8; 32]; 64].into_boxed_slice());
    let _ = drain_all(&mut p_bound, 3);

    let owner_arc: Arc<[u8]> = Arc::from([9u8; 8]);
    {
        let mut p_drop = Pipeline::<usize, Arc<[u8]>>::new(Mode::Plain, Limits { messages: 1, rooms: 0 });
        let m0 = block_on(p_drop.message(0, None));
        p_drop.end(m0);
        block_on(p_drop.ready());
        assert_eq!(p_drop.events.len(), 1);
        let m1 = block_on(p_drop.message(1, None));
        p_drop.owned(m1, Arc::clone(&owner_arc));
        p_drop.publish_open();
        while p_drop.has_in_flight_work() {
            if !p_drop.storage().slot.get().source.run_waiting_action() {
                p_drop.storage().slot.get().source.wake_for_waiting();
                std::thread::yield_now();
            }
        }
        assert_eq!(Arc::strong_count(&owner_arc), 2);
    }
    assert_eq!(Arc::strong_count(&owner_arc), 1);

    {
        let mut p_ab = Pipeline::<usize>::new(Mode::Plain, Limits { messages: 2, rooms: 1 });
        let pnode = p_ab.free_pieces.pop_front().unwrap();
        p_ab.storage().pieces[pnode as usize].done.store(false, Ordering::SeqCst);
        unsafe { *p_ab.storage().pieces[pnode as usize].next.get() = NONE };
        p_ab.room_streams[0] = RoomStream { len: ROOM_LEN as u64, head_piece: pnode, tail_piece: pnode, piece_slot_pos: 0, stack_len: 0, merged_pieces: 0 };
        p_ab.piece_slots.push(0);
        let pending_ep = p_ab.storage().slot.get().group_completed[0].load(Ordering::SeqCst) + 5;
        p_ab.slots[0] = SlotMeta { tag: Some(77), kind: SlotKind::WaitAborted { group: 0, epoch: pending_ep }, mode: SlotMode::Default };
        p_ab.free_slots.pop_front();
        p_ab.end_queue.push_back(0);
        assert!(p_ab.try_reap_one().is_none());
        p_ab.storage().pieces[pnode as usize].done.store(true, Ordering::SeqCst);
        assert!(p_ab.try_reap_one().is_none());
        p_ab.storage().slot.get().group_completed[0].store(pending_ep, Ordering::SeqCst);
        assert!(matches!(p_ab.try_reap_one(), Some(Event::Aborted { tag: 77, owner: None })));
    }
}

#[test]
fn per_message_modes_match_reference_across_all_paths() {
    crate::initialize_multithreaded(None);
    let key_a = [0x11u8; 32];
    let key_b = [0x22u8; 32];
    let ctx_a = "pipeline per-message mode test A";
    let ctx_b = "pipeline per-message mode test B";
    let dk_a = crate::throughput::context_key(ctx_a);
    let dk_b = crate::throughput::context_key(ctx_b);

    let ref_hash = |mode: Mode, data: &[u8]| -> [u8; 32] {
        let mut h = blake3_servil_core::convenience::Hasher::new(mode, None);
        h.update(data);
        *h.finalize().as_bytes()
    };

    let collect_hashes = |pipe: &mut Pipeline<usize, Vec<u8>>, n: usize| -> Vec<(usize, [u8; 32])> {
        drain_all(pipe, n)
            .into_iter()
            .map(|ev| match ev {
                Event::Hashed { tag, hash, .. } => (tag, *hash.as_bytes()),
                _ => panic!("expected Event::Hashed"),
            })
            .collect()
    };

    let mut pipe = Pipeline::<usize, Vec<u8>>::new(Mode::Plain, Limits { messages: 16, rooms: 4 });
    let mut expected: Vec<(usize, [u8; 32])> = Vec::new();
    let mut tag = 0usize;

    // 1. Empty messages across all four Mode variants (including default `message()`).
    let modes = [None, Some(Mode::Plain), Some(Mode::Keyed(&key_a)), Some(Mode::Keyed(&key_b)), Some(Mode::DeriveKey(ctx_a)), Some(Mode::DeriveKeyWith(&dk_b))];
    for om in modes {
        let m = match om {
            None => block_on(pipe.message(tag, None)),
            Some(mode) => block_on(pipe.message_with(mode, tag, None)),
        };
        pipe.end(m);
        expected.push((tag, ref_hash(om.unwrap_or(Mode::Plain), &[])));
        tag += 1;
    }
    assert_eq!(collect_hashes(&mut pipe, expected.len()), expected);
    expected.clear();

    // 2. Short owned messages: alternating modes AND consecutive same-mode
    // (explicit Plain shares an open group; every custom mode dispatches its
    // own closed singleton group immediately).
    let short_cases: &[(Option<Mode>, usize)] = &[
        (None, 32),
        (Some(Mode::Plain), 64),
        (Some(Mode::Plain), 64),
        (Some(Mode::Keyed(&key_a)), 48),
        (Some(Mode::Keyed(&key_a)), 80),
        (Some(Mode::Keyed(&key_b)), 48),
        (Some(Mode::DeriveKeyWith(&dk_a)), 96),
        (Some(Mode::DeriveKeyWith(&dk_a)), 128),
        (Some(Mode::DeriveKey(ctx_b)), 64),
        (Some(Mode::DeriveKey(ctx_b)), 64),
        (None, 1024),
    ];
    let mut plain_group_epoch = None;
    let mut custom_group_epoch = None;
    for (i, &(om, len)) in short_cases.iter().enumerate() {
        let data: Vec<u8> = (0..len).map(|j| ((i * 31 + j * 7) & 0xff) as u8).collect();
        let exp = ref_hash(om.unwrap_or(Mode::Plain), &data);
        let ep_before = pipe.next_group_epoch;
        let m = match om {
            None => block_on(pipe.message(tag, Some(len as u64))),
            Some(mode) => block_on(pipe.message_with(mode, tag, Some(len as u64))),
        };
        pipe.owned(m, data);
        match om {
            Some(Mode::Plain) => {
                custom_group_epoch = None;
                let (_, open_ep) = pipe.open_group.expect("short explicit Plain stays in an open group");
                match plain_group_epoch {
                    None => {
                        assert_eq!(pipe.next_group_epoch, ep_before + 1, "first explicit Plain opens its own group");
                        plain_group_epoch = Some(open_ep);
                    }
                    Some(first_ep) => assert_eq!(open_ep, first_ep, "consecutive explicit Plain shorts share one group"),
                }
            }
            Some(_) => {
                plain_group_epoch = None;
                let (_, open_ep) = pipe.open_group.expect("short custom stays in an open per-member group");
                match custom_group_epoch {
                    None => {
                        assert_eq!(pipe.next_group_epoch, ep_before + 1, "first custom short submission {i} opens its own group");
                        custom_group_epoch = Some(open_ep);
                    }
                    Some(first_ep) => assert_eq!(open_ep, first_ep, "consecutive custom shorts share one group without comparing keys"),
                }
            }
            None => {
                plain_group_epoch = None;
                custom_group_epoch = None;
            }
        }
        expected.push((tag, exp));
        tag += 1;
    }
    assert_eq!(collect_hashes(&mut pipe, expected.len()), expected);
    expected.clear();

    // 3. Multi-piece owned, lent, and streaming room messages with distinct per-message modes.
    let long_len = 2 * ROOM_LEN + 137;
    let owned_long: Vec<u8> = (0..long_len).map(|j| ((j * 13 + 3) & 0xff) as u8).collect();
    let lent_long: Vec<u8> = (0..long_len).map(|j| ((j * 17 + 9) & 0xff) as u8).collect();
    let stream_long: Vec<u8> = (0..long_len).map(|j| ((j * 23 + 5) & 0xff) as u8).collect();
    let stream_short: Vec<u8> = (0..120).map(|j| ((j * 29 + 1) & 0xff) as u8).collect();

    let m_owned = block_on(pipe.message_with(Mode::Keyed(&key_a), tag, Some(long_len as u64)));
    expected.push((tag, ref_hash(Mode::Keyed(&key_a), &owned_long)));
    pipe.owned(m_owned, owned_long);
    tag += 1;

    let m_lent = block_on(pipe.message_with(Mode::DeriveKeyWith(&dk_b), tag, Some(long_len as u64)));
    expected.push((tag, ref_hash(Mode::DeriveKeyWith(&dk_b), &lent_long)));
    let guard = unsafe { pipe.lent(m_lent, &lent_long) };
    tag += 1;

    let mut m_stream = block_on(pipe.message_with(Mode::DeriveKey(ctx_a), tag, Some(long_len as u64)));
    expected.push((tag, ref_hash(Mode::DeriveKey(ctx_a), &stream_long)));
    for chunk in stream_long.chunks(ROOM_LEN) {
        let mut r = block_on(pipe.room());
        r.bytes_mut()[..chunk.len()].copy_from_slice(chunk);
        pipe.commit(&mut m_stream, &mut r, chunk.len());
    }
    pipe.end(m_stream);
    tag += 1;

    let mut m_short_room = block_on(pipe.message_with(Mode::Keyed(&key_b), tag, None));
    expected.push((tag, ref_hash(Mode::Keyed(&key_b), &stream_short)));
    {
        let mut r = block_on(pipe.room());
        r.bytes_mut()[..stream_short.len()].copy_from_slice(&stream_short);
        pipe.commit(&mut m_short_room, &mut r, stream_short.len());
    }
    pipe.end(m_short_room);
    tag += 1;

    let mut got = Vec::new();
    while got.len() < expected.len() {
        if let Some(ev) = pipe.next_event() {
            if let Event::Hashed { tag: t, hash, .. } = ev {
                got.push((t, *hash.as_bytes()));
            }
        } else {
            block_on(pipe.ready());
        }
    }
    drop(guard);
    assert_eq!(got, expected);

    // 4. Short and multi-piece batches with per-message modes.
    for &(mode, count, msg_len) in &[(Mode::Keyed(&key_a), 8usize, 64usize), (Mode::DeriveKeyWith(&dk_b), 2048usize, 64usize)] {
        let mut b = OwnedBatch::new(msg_len, count);
        for i in 0..count {
            b.message_mut(i).fill(((i * 5 + 1) & 0xff) as u8);
        }
        let digests = vec![[0u8; 32]; count].into_boxed_slice();
        let bm = block_on(pipe.message_with(mode, tag, None));
        pipe.batch(bm, b, digests);
        tag += 1;
        let ev = loop {
            if let Some(ev) = pipe.next_event() {
                break ev;
            }
            block_on(pipe.ready());
        };
        let Event::Batch { mut batch, digests, .. } = ev else {
            panic!("expected Event::Batch");
        };
        for i in 0..count {
            assert_eq!(digests[i], ref_hash(mode, batch.message_mut(i)));
        }
    }

    // 5. Key-independent group dispatch: identical vs distinct secret keys
    //    must coalesce into the exact same single MemberGroup without ever
    //    comparing keys.
    let mut p_same = Pipeline::<usize, Vec<u8>>::new(Mode::Plain, Limits { messages: 8, rooms: 0 });
    let e0 = p_same.next_group_epoch;
    for i in 0..2 {
        let m = block_on(p_same.message_with(Mode::Keyed(&key_a), i, None));
        p_same.owned(m, vec![i as u8; 64]);
    }
    let same_groups = p_same.next_group_epoch - e0;
    let got_same = collect_hashes(&mut p_same, 2);
    assert_eq!(got_same[0], (0, ref_hash(Mode::Keyed(&key_a), &[0u8; 64])));
    assert_eq!(got_same[1], (1, ref_hash(Mode::Keyed(&key_a), &[1u8; 64])));

    let mut p_diff = Pipeline::<usize, Vec<u8>>::new(Mode::Plain, Limits { messages: 8, rooms: 0 });
    let e1 = p_diff.next_group_epoch;
    let m0 = block_on(p_diff.message_with(Mode::Keyed(&key_a), 0, None));
    p_diff.owned(m0, vec![0u8; 64]);
    let m1 = block_on(p_diff.message_with(Mode::Keyed(&key_b), 1, None));
    p_diff.owned(m1, vec![1u8; 64]);
    let diff_groups = p_diff.next_group_epoch - e1;
    let got_diff = collect_hashes(&mut p_diff, 2);
    assert_eq!(got_diff[0], (0, ref_hash(Mode::Keyed(&key_a), &[0u8; 64])));
    assert_eq!(got_diff[1], (1, ref_hash(Mode::Keyed(&key_b), &[1u8; 64])));
    assert_eq!(same_groups, diff_groups, "keyed group dispatch must not depend on secret key equality");
    assert_eq!(same_groups, 1);

    // 5b. Multi-lane Custom group (1..=64 distinct keys, mixed Keyed +
    //     DeriveKey, lengths 0..=64 B and > 64 B in one coalesced group).
    {
        let n = 41usize;
        let mut p_mix = Pipeline::<usize, Vec<u8>>::new(Mode::Plain, Limits { messages: n, rooms: 0 });
        let mut expected = Vec::with_capacity(n);
        for i in 0..n {
            let len = if i == 17 {
                200
            } else if i == 31 {
                0
            } else if i % 5 == 0 {
                (i * 7) % 64
            } else {
                64
            };
            let data: Vec<u8> = (0..len).map(|j| ((i * 31 + j * 13) & 0xff) as u8).collect();
            let mut key = [0u8; 32];
            for (k, b) in key.iter_mut().enumerate() {
                *b = ((i * 19 + k * 7 + 3) & 0xff) as u8;
            }
            let ctx = format!("derive-ctx-{i}");
            let mode = if i % 3 == 0 { Mode::DeriveKey(&ctx) } else { Mode::Keyed(&key) };
            expected.push((i, ref_hash(mode, &data)));
            let m = block_on(p_mix.message_with(mode, i, Some(len as u64)));
            p_mix.owned(m, data);
        }
        assert_eq!(collect_hashes(&mut p_mix, n), expected);

        // Sweep SIMD tile boundaries: scalar-only (1..=3), padded (4..=7, 9..=15),
        // exact tiles (8, 16, 32), and full+tail (17, 33) short custom groups.
        for &count in &[1usize, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 32, 33] {
            let mut p_sz = Pipeline::<usize, Vec<u8>>::new(Mode::Plain, Limits { messages: count, rooms: 0 });
            let mut exp_sz = Vec::with_capacity(count);
            for i in 0..count {
                let len = if i == count - 1 { (i * 11) % 65 } else { 64 };
                let data: Vec<u8> = (0..len).map(|j| ((count * 17 + i * 29 + j * 5) & 0xff) as u8).collect();
                let mut key = [0u8; 32];
                for (k, b) in key.iter_mut().enumerate() {
                    *b = ((count * 7 + i * 23 + k * 11) & 0xff) as u8;
                }
                let ctx = format!("tile-ctx-{count}-{i}");
                let mode = if i % 4 == 0 { Mode::DeriveKey(&ctx) } else { Mode::Keyed(&key) };
                exp_sz.push((i, ref_hash(mode, &data)));
                let m = block_on(p_sz.message_with(mode, i, Some(len as u64)));
                p_sz.owned(m, data);
            }
            assert_eq!(collect_hashes(&mut p_sz, count), exp_sz, "custom group count={count}");
        }
    }

    // 6. RPIT lifetime independence (`+ use<'p, T, B>`) and unpolled drop.
    fn open_with_local_ctx<'p>(p: &'p mut Pipeline<usize, Vec<u8>>, tag: usize) -> impl Future<Output = Message> + use<'p> {
        let local_ctx = String::from("ephemeral local derive context");
        p.message_with(Mode::DeriveKey(&local_ctx), tag, None)
    }
    // Drop an unpolled message_with future without affecting pipeline state.
    let _unpolled = pipe.message_with(Mode::Keyed(&key_a), 9999, None);
    drop(_unpolled);
    let m_local = block_on(open_with_local_ctx(&mut pipe, tag));
    pipe.owned(m_local, vec![0xAB; 64]);
    let got_local = collect_hashes(&mut pipe, 1);
    assert_eq!(got_local, vec![(tag, ref_hash(Mode::DeriveKey("ephemeral local derive context"), &[0xAB; 64]))]);

    // 7. Keyed-default Pipeline: adjacent same-length Default -> Plain and
    //    Default -> Custom transitions must flush open groups (killing both
    //    `|| -> &&` mutants in `push_member`), plus room-pressure flush.
    let mut p_keyed = Pipeline::<usize, Vec<u8>>::new(Mode::Keyed(&key_a), Limits { messages: 8, rooms: 1 });
    let md0 = block_on(p_keyed.message(0, None));
    p_keyed.owned(md0, vec![0x11; 64]);
    let mp1 = block_on(p_keyed.message_with(Mode::Plain, 1, None));
    p_keyed.owned(mp1, vec![0x22; 64]);
    let mc2 = block_on(p_keyed.message_with(Mode::Keyed(&key_b), 2, None));
    p_keyed.owned(mc2, vec![0x33; 64]);
    let got_k = collect_hashes(&mut p_keyed, 3);
    assert_eq!(got_k[0], (0, ref_hash(Mode::Keyed(&key_a), &[0x11; 64])));
    assert_eq!(got_k[1], (1, ref_hash(Mode::Plain, &[0x22; 64])));
    assert_eq!(got_k[2], (2, ref_hash(Mode::Keyed(&key_b), &[0x33; 64])));

    // Room-pressure flush on Keyed-default Pipeline with explicit Plain room.
    let mut mr0 = block_on(p_keyed.message(10, None));
    let mut mr1 = block_on(p_keyed.message_with(Mode::Plain, 11, None));
    {
        let mut r = block_on(p_keyed.room());
        r.bytes_mut()[..64].fill(0x44);
        p_keyed.commit(&mut mr0, &mut r, 64);
        r.bytes_mut()[..64].fill(0x55);
        p_keyed.commit(&mut mr1, &mut r, 64);
    }
    // Re-acquiring the only room forces flush_sealed_short_rooms before end().
    let r2 = block_on(p_keyed.room());
    drop(r2);
    p_keyed.end(mr1);
    p_keyed.end(mr0);
    let got_r = collect_hashes(&mut p_keyed, 2);
    assert_eq!(got_r[0], (11, ref_hash(Mode::Plain, &[0x55; 64])));
    assert_eq!(got_r[1], (10, ref_hash(Mode::Keyed(&key_a), &[0x44; 64])));

    // 8. Dropping a Pending MessageOpenFut (override mode) must clear the registered Waker.
    struct NoopWake;
    impl std::task::Wake for NoopWake {
        fn wake(self: Arc<Self>) {}
    }
    let mut p1 = Pipeline::<usize, Vec<u8>>::new(Mode::Plain, Limits { messages: 1, rooms: 0 });
    let cur_epoch = p1.storage().slot.get().group_completed[0].load(Ordering::SeqCst);
    let pending_epoch = cur_epoch + 1;
    p1.slots[0] = SlotMeta { tag: Some(0), kind: SlotKind::WaitAborted { group: 0, epoch: pending_epoch }, mode: SlotMode::Default };
    p1.free_slots.pop_front();
    p1.end_queue.push_back(0);
    let wake_arc = Arc::new(NoopWake);
    {
        let waker = Waker::from(Arc::clone(&wake_arc));
        let mut cx = Context::from_waker(&waker);
        let mut fut = Box::pin(p1.message_with(Mode::Keyed(&key_a), 1, None));
        assert!(fut.as_mut().poll(&mut cx).is_pending());
        drop(waker);
        assert_eq!(Arc::strong_count(&wake_arc), 2, "Pending poll must register waker");
        drop(fut);
    }
    assert_eq!(Arc::strong_count(&wake_arc), 1, "Dropping Pending MessageOpenFut must clear waker");
    p1.storage().slot.get().group_completed[0].store(pending_epoch, Ordering::SeqCst);
    assert!(matches!(p1.try_reap_one(), Some(Event::Aborted { tag: 0, owner: None })));
}

#[test]
fn packed_batches_in_pipeline_match_reference() {
    use crate::throughput::Packed;
    let key = [0x66u8; 32];
    let fill_msg = |dst: &mut [u8], tag: usize, idx: usize| {
        // Encode full u32 index + position-dependent bytes so no period-256
        // aliasing hides offset bugs across multi-piece batch tasks.
        let idx_bytes = (idx as u32).to_le_bytes();
        let tag_byte = (tag as u8).wrapping_mul(31).wrapping_add(7);
        for (j, b) in dst.iter_mut().enumerate() {
            *b = if j < 4 {
                idx_bytes[j] ^ tag_byte
            } else {
                ((idx.wrapping_mul(17).wrapping_add(j.wrapping_mul(13)).wrapping_add(tag.wrapping_mul(5))) & 0xff) as u8
            };
        }
    };

    // 1. Packed<32> (inferred without turbofish!): empty, small (MemberGroup),
    //    multi-piece BLINCS batch (6,144 msgs -> 6 pieces), and 1,025-msg tail
    //    checking per-piece sme2 flag (piece 0: 1,024 msgs >= SME2_MIN_LEN,
    //    piece 1: 1 msg < SME2_MIN_LEN).
    let mut p32_pipe: Pipeline<_, (), Packed<32>> = Pipeline::new(Mode::Plain, Limits { messages: 4, rooms: 0 });
    for &(tag, count, mode) in &[(0usize, 0usize, Mode::Plain), (1, 37, Mode::Plain), (2, 6144, Mode::Keyed(&key)), (3, 1025, Mode::Plain)] {
        let mut batch = Packed::<32>::new(count);
        for i in 0..count {
            fill_msg(&mut batch[i], tag, i);
        }
        let digests = vec![[0u8; 32]; count].into_boxed_slice();
        let m = block_on(p32_pipe.message_with(mode, tag, None));
        let slot_idx = m.slot as usize;
        p32_pipe.batch(m, batch, digests);
        let got_pieces = if count >= 1024 { unsafe { (*p32_pipe.storage().multi[slot_idx].get()).pieces } } else { 0 };
        let tail_sme2 =
            if count == 1025 { Some((p32_pipe.bufs.action_buf[0] & ACTION_SME2 != 0, p32_pipe.bufs.action_buf[1] & ACTION_SME2 != 0)) } else { None };
        let ev = loop {
            if let Some(ev) = p32_pipe.next_event() {
                break ev;
            }
            block_on(p32_pipe.ready());
        };
        if count == 6144 {
            // Verify 6,144 x 32 B split into 6 compression-work pieces (1,024 msgs each).
            assert_eq!(got_pieces, 6);
        }
        if let Some((p0_sme2, p1_sme2)) = tail_sme2 {
            assert_eq!(got_pieces, 2);
            assert_eq!(p0_sme2, 1024 * crate::BLOCK_LEN >= SME2_MIN_LEN);
            assert!(!p1_sme2, "1-message tail piece must not claim Sme2Turn");
        }
        let Event::Batch { tag: got_tag, batch, digests } = ev else {
            panic!("expected Event::Batch");
        };
        assert_eq!(got_tag, tag);
        for i in 0..count {
            let want = *blake3_servil_core::convenience::hash_with(mode, &batch[i]).as_bytes();
            assert_eq!(digests[i], want, "Packed<32> tag={tag} msg={i}");
        }
    }

    // 2. Compression-work flushing in push_member: 1,023 x 32 B (32,736 raw B,
    //    65,472 work B < 65,536) stays in open_group, then +1 x 32 B pushes
    //    work bytes to 65,536 == TASK_LEN and flushes open_group immediately
    //    (raw bytes would only be 32,768 < TASK_LEN).
    {
        let mut flush_pipe: Pipeline<_, (), Packed<32>> = Pipeline::new(Mode::Plain, Limits { messages: 4, rooms: 0 });
        let mut b1 = Packed::<32>::new(1023);
        for i in 0..1023 {
            fill_msg(&mut b1[i], 10, i);
        }
        let m1 = block_on(flush_pipe.message(10usize, None));
        flush_pipe.batch(m1, b1, vec![[0u8; 32]; 1023].into_boxed_slice());
        assert!(flush_pipe.open_group.is_some(), "1023 x 32 B (< TASK_LEN work) stays buffered");
        let mut b2 = Packed::<32>::new(1);
        fill_msg(&mut b2[0], 11, 0);
        let m2 = block_on(flush_pipe.message(11usize, None));
        flush_pipe.batch(m2, b2, vec![[0u8; 32]; 1].into_boxed_slice());
        assert!(flush_pipe.open_group.is_none(), "1023 + 1 x 32 B reaches TASK_LEN compression work and flushes");
        let events = drain_all(&mut flush_pipe, 2);
        for ev in events {
            let Event::Batch { batch, digests, .. } = ev else { panic!("expected Event::Batch") };
            for i in 0..batch.len() {
                assert_eq!(digests[i], *blake3_servil_core::convenience::hash(&batch[i]).as_bytes());
            }
        }
    }

    // 3. Packed<16> and Packed<64> (small + multi-piece) and owned Vec<[u8; 32]>.
    let mut p16_pipe = Pipeline::<usize, (), Packed<16>>::new(Mode::Plain, Limits { messages: 2, rooms: 0 });
    for &count in &[17usize, 2051] {
        let mut batch = Packed::<16>::new(count);
        for i in 0..count {
            fill_msg(&mut batch[i], 4, i);
        }
        let m = block_on(p16_pipe.message(count, None));
        p16_pipe.batch(m, batch, vec![[0u8; 32]; count].into_boxed_slice());
        let Event::Batch { batch, digests, .. } = drain_all(&mut p16_pipe, 1).pop().unwrap() else {
            panic!("expected Event::Batch");
        };
        for i in 0..count {
            assert_eq!(digests[i], *blake3_servil_core::convenience::hash(&batch[i]).as_bytes());
        }
    }

    let mut p64_pipe = Pipeline::<usize, (), Packed<64>>::new(Mode::Keyed(&key), Limits { messages: 2, rooms: 0 });
    for &count in &[19usize, 1500] {
        let mut batch = Packed::<64>::new(count);
        for i in 0..count {
            fill_msg(&mut batch[i], 5, i);
        }
        let m = block_on(p64_pipe.message(count, None));
        p64_pipe.batch(m, batch, vec![[0u8; 32]; count].into_boxed_slice());
        let Event::Batch { batch, digests, .. } = drain_all(&mut p64_pipe, 1).pop().unwrap() else {
            panic!("expected Event::Batch");
        };
        for i in 0..count {
            assert_eq!(digests[i], *blake3_servil_core::convenience::hash_with(Mode::Keyed(&key), &batch[i]).as_bytes());
        }
    }

    let mut owned_pipe = Pipeline::<usize, Vec<u8>, crate::throughput::OwnedBatch>::new(Mode::Plain, Limits { messages: 2, rooms: 0 });
    let mut owned_batch = crate::throughput::OwnedBatch::new(32, 1200);
    for (i, msg) in owned_batch.messages_mut().enumerate() {
        fill_msg(msg, 6, i);
    }
    let m = block_on(owned_pipe.message(1, None));
    owned_pipe.batch(m, owned_batch, vec![[0u8; 32]; 1200].into_boxed_slice());
    let Event::Batch { batch, digests, .. } = drain_all(&mut owned_pipe, 1).pop().unwrap() else {
        panic!("expected Event::Batch");
    };
    for i in 0..1200 {
        let mut want_msg = [0u8; 32];
        fill_msg(&mut want_msg, 6, i);
        assert_eq!(digests[i], *blake3_servil_core::convenience::hash(&want_msg).as_bytes());
    }
    assert_eq!(batch.len(), 1200);

    // Verify Pipeline::with_owners still infers P = OwnedBatch with no batch() call,
    // and OwnedBatch works directly through with_batches.
    let mut inferred_owners: Pipeline<_, Vec<u8>> = Pipeline::new(Mode::Plain, Limits { messages: 1, rooms: 0 });
    let mo = block_on(inferred_owners.message(9usize, None));
    inferred_owners.owned(mo, vec![0x42u8; 64]);
    let Event::Hashed { tag: 9, hash, .. } = drain_all(&mut inferred_owners, 1).pop().unwrap() else {
        panic!("expected Event::Hashed");
    };
    assert_eq!(hash, blake3_servil_core::convenience::hash(&[0x42u8; 64]));

    let mut ob_pipe: Pipeline<_> = Pipeline::new(Mode::Plain, Limits { messages: 2, rooms: 0 });
    let mut ob = crate::throughput::OwnedBatch::new(100, 600);
    for (i, msg) in ob.messages_mut().enumerate() {
        fill_msg(msg, 7, i);
    }
    let mb = block_on(ob_pipe.message(7usize, None));
    ob_pipe.batch(mb, ob, vec![[0u8; 32]; 600].into_boxed_slice());
    let Event::Batch { tag: 7, batch, digests } = drain_all(&mut ob_pipe, 1).pop().unwrap() else {
        panic!("expected Event::Batch");
    };
    for i in 0..600 {
        let mut want_msg = [0u8; 100];
        fill_msg(&mut want_msg, 7, i);
        assert_eq!(digests[i], *blake3_servil_core::convenience::hash(&want_msg).as_bytes());
    }
    assert_eq!(batch.len(), 600);
}

/// Panicking inside an owner's `AsRef::as_ref` drops the owner in place,
/// aborts the slot cleanly, keeps `open_messages` exact, and lets the
/// single-slot Pipeline keep serving subsequent messages (#465).
#[test]
fn panicking_as_ref_aborts_slot_and_keeps_pipeline_usable() {
    struct MaybePanicOwner {
        bytes: [u8; 16],
        drops: Arc<AtomicUsize>,
        panic: bool,
    }
    impl AsRef<[u8]> for MaybePanicOwner {
        fn as_ref(&self) -> &[u8] {
            if self.panic {
                panic!("deliberate as_ref panic");
            }
            &self.bytes
        }
    }
    impl Drop for MaybePanicOwner {
        fn drop(&mut self) {
            self.drops.fetch_add(1, Ordering::SeqCst);
        }
    }
    let drops = Arc::new(AtomicUsize::new(0));
    let mut p = Pipeline::<u32, MaybePanicOwner>::new(Mode::Plain, Limits { messages: 1, rooms: 0 });
    let m1 = block_on(p.message(1, None));
    let res = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
        p.owned(m1, MaybePanicOwner { bytes: [0xaa; 16], drops: Arc::clone(&drops), panic: true });
    }));
    assert!(res.is_err(), "panicking as_ref must unwind");
    assert_eq!(drops.load(Ordering::SeqCst), 1, "owner must be dropped on as_ref unwind");
    assert_eq!(p.open_messages, 0, "open_messages must reflect aborted slot");
    block_on(p.ready());
    assert!(matches!(p.next_event(), Some(Event::Aborted { tag: 1, owner: None })), "aborted slot must yield Event::Aborted");

    // Slot must be back on free_slots so a subsequent message succeeds without hanging.
    let m2 = block_on(p.message(2, None));
    p.owned(m2, MaybePanicOwner { bytes: [0x55; 16], drops: Arc::clone(&drops), panic: false });
    let Event::Hashed { tag: 2, hash, owner } = drain_all(&mut p, 1).pop().unwrap() else {
        panic!("expected Event::Hashed");
    };
    assert_eq!(hash, blake3_servil_core::convenience::hash(&[0x55; 16]));
    drop(owner);
    assert_eq!(drops.load(Ordering::SeqCst), 2);
}

/// Rejected `owned`, `lent`, and `batch` calls (bytes given two ways or
/// mismatched batch digest count) abort the slot and release any Room
/// credit so a 1-message / 1-room Pipeline stays usable after `catch_unwind` (#465).
#[test]
fn rejected_owned_lent_and_batch_abort_slot_and_release_room() {
    let mut p = Pipeline::<u32, Vec<u8>>::new(Mode::Plain, Limits { messages: 1, rooms: 1 });

    // 1. owned after Room commit releases room and aborts slot.
    let mut m1 = block_on(p.message(1, None));
    let mut r1 = block_on(p.room());
    r1.bytes_mut()[..8].copy_from_slice(b"12345678");
    p.commit(&mut m1, &mut r1, 8);
    drop(r1);
    let res = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
        p.owned(m1, vec![1, 2, 3]);
    }));
    assert!(res.is_err(), "owned after commit must panic");
    block_on(p.ready());
    assert!(matches!(p.next_event(), Some(Event::Aborted { tag: 1, owner: None })));

    // 2. lent after Room commit releases room and aborts slot.
    let mut m2 = block_on(p.message(2, None));
    let mut r2 = block_on(p.room());
    r2.bytes_mut()[..4].copy_from_slice(b"abcd");
    p.commit(&mut m2, &mut r2, 4);
    drop(r2);
    let res = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
        let _ = unsafe { p.lent(m2, b"efgh") };
    }));
    assert!(res.is_err(), "lent after commit must panic");
    block_on(p.ready());
    assert!(matches!(p.next_event(), Some(Event::Aborted { tag: 2, owner: None })));

    // 3. owned after whole-room OpenRooms commit releases room and aborts slot.
    let mut m3 = block_on(p.message(3, None));
    let mut r3 = block_on(p.room());
    r3.bytes_mut().fill(0xab);
    p.commit(&mut m3, &mut r3, ROOM_LEN);
    drop(r3);
    assert!(matches!(p.slots[m3.slot as usize].kind, SlotKind::OpenRooms { .. }));
    let res = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
        p.owned(m3, vec![9, 8, 7]);
    }));
    assert!(res.is_err(), "owned after OpenRooms commit must panic");
    block_on(p.ready());
    assert!(matches!(p.next_event(), Some(Event::Aborted { tag: 3, owner: None })));

    // 4. lent after OpenShortDispatched (flushed short room) aborts cleanly.
    let mut m4 = block_on(p.message(4, None));
    let mut r4 = block_on(p.room());
    r4.bytes_mut()[..12].copy_from_slice(b"short-in-flt");
    p.commit(&mut m4, &mut r4, 12);
    drop(r4);
    p.flush_sealed_short_rooms();
    assert!(matches!(p.slots[m4.slot as usize].kind, SlotKind::OpenShortDispatched { .. }));
    let res = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
        let _ = unsafe { p.lent(m4, b"extra") };
    }));
    assert!(res.is_err(), "lent after OpenShortDispatched must panic");
    block_on(p.ready());
    assert!(matches!(p.next_event(), Some(Event::Aborted { tag: 4, owner: None })));

    // 5. batch with bytes given two ways (after Room commit) aborts cleanly.
    let mut m5 = block_on(p.message(5, None));
    let mut r5 = block_on(p.room());
    r5.bytes_mut()[..4].copy_from_slice(b"room");
    p.commit(&mut m5, &mut r5, 4);
    drop(r5);
    let batch_two_ways = OwnedBatch::new(1, 64);
    let res = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
        p.batch(m5, batch_two_ways, vec![[0u8; 32]; 1].into_boxed_slice());
    }));
    assert!(res.is_err(), "batch after commit must panic");
    block_on(p.ready());
    assert!(matches!(p.next_event(), Some(Event::Aborted { tag: 5, owner: None })));

    // 6. batch with mismatched digest count aborts slot cleanly.
    let m6 = block_on(p.message(6, None));
    let bad_batch = OwnedBatch::new(2, 64);
    let res = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
        p.batch(m6, bad_batch, vec![[0u8; 32]; 1].into_boxed_slice());
    }));
    assert!(res.is_err(), "batch with wrong digest len must panic");
    block_on(p.ready());
    assert!(matches!(p.next_event(), Some(Event::Aborted { tag: 6, owner: None })));

    // 7. Both the single message slot and single room must now work end to end.
    let mut m7 = block_on(p.message(7, None));
    let mut r7 = block_on(p.room());
    r7.bytes_mut()[..5].copy_from_slice(b"hello");
    p.commit(&mut m7, &mut r7, 5);
    drop(r7);
    p.end(m7);
    let Event::Hashed { tag: 7, hash, .. } = drain_all(&mut p, 1).pop().unwrap() else {
        panic!("expected Event::Hashed");
    };
    assert_eq!(hash, blake3_servil_core::convenience::hash(b"hello"));
}

/// A one-thread pool allocates zero worker ticket slots and recycles its
/// `PipeSlot` across Pipelines (including multi-piece loans) without
/// allocating a fresh slot.
#[test]
fn one_thread_pool_pipeline_allocates_zero_worker_tickets() {
    const ENV: &str = "BLAKE3_PIPELINE_ONE_THREAD_TICKETS";
    if std::env::var_os(ENV).is_some() {
        crate::initialize_multithreaded(core::num::NonZeroUsize::new(1));
        let mut p = Pipeline::<u32>::new(Mode::Plain, Limits { messages: 1024, rooms: 0 });
        assert!(p.source_slot.is_none(), "one-thread pool must not register a worker Source");
        assert_eq!(p.pipe_slot.source.actions_len(), 0, "one-thread pool must allocate zero ticket slots");
        assert_eq!(p.pipe_slot.loan_completed.len(), 1024);
        assert_eq!(p.pipe_slot.group_completed.len(), 256);
        let slot_ptr = p.pipe_slot as *const PipeSlot as usize;
        let made_after_p = PIPE_SLOTS_MADE.load(Ordering::Relaxed);
        // Prove the synchronous execution path hashes messages and recycles the slot.
        let msg = [0x5Au8; 64];
        let m = block_on(p.message(7, None));
        // Sound: `lent` is held across `ready()` and dropped only after completion.
        let lent = unsafe { p.lent(m, &msg) };
        block_on(p.ready());
        drop(lent);
        match p.next_event() {
            Some(Event::Hashed { tag: 7, hash, .. }) => assert_eq!(hash.as_bytes(), blake3::hash(&msg).as_bytes()),
            _ => panic!("expected Hashed event"),
        }
        drop(p);
        let mut p2 = Pipeline::<u32>::new(Mode::Plain, Limits { messages: 16, rooms: 2 });
        assert_eq!(p2.pipe_slot as *const PipeSlot as usize, slot_ptr, "one-thread PipeSlot must be recycled by identity");
        assert_eq!(PIPE_SLOTS_MADE.load(Ordering::Relaxed), made_after_p, "recycling one-thread PipeSlot allocates no new slot");
        assert_eq!(p2.pipe_slot.source.actions_len(), 0, "reused one-thread PipeSlot keeps zero ticket slots");
        // Exercise a multi-piece (> TASK_LEN) loan across the recycled slot.
        let big = vec![0xA5u8; 200_000];
        let m2 = block_on(p2.message(9, None));
        // Sound: `lent2` is held across `ready()` and dropped only after completion.
        let lent2 = unsafe { p2.lent(m2, &big) };
        block_on(p2.ready());
        drop(lent2);
        match p2.next_event() {
            Some(Event::Hashed { tag: 9, hash, .. }) => assert_eq!(hash.as_bytes(), blake3::hash(&big).as_bytes()),
            _ => panic!("expected Hashed event for multi-piece loan"),
        }
        return;
    }
    let exe = std::env::current_exe().unwrap();
    let out = std::process::Command::new(&exe)
        .env(ENV, "1")
        .args(["--exact", "pipeline::test::one_thread_pool_pipeline_allocates_zero_worker_tickets", "--nocapture"])
        .output()
        .unwrap();
    let stdout = std::string::String::from_utf8_lossy(&out.stdout);
    let stderr = std::string::String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success() && stdout.contains("1 passed"),
        "one-thread ticket-capacity check failed: status={:?}\nstdout:\n{stdout}\nstderr:\n{stderr}",
        out.status
    );
}

/// Pure aggregate deadline selector for
/// [`forked_child_stops_in_acquire_free_group_and_alloc_piece_node`]:
/// `-P mutants` and `-P mutants-map` always get 8 s (well below nextest's
/// 15 s / 30 s mutants clocks even if `BLAKE3_EMULATED` is inherited),
/// `-P emulated` or an active emulator (`BLAKE3_EMULATED` non-empty and
/// non-zero, or Cargo's SDE/QEMU target runner) gets 30 s, and native runs
/// get 8 s (#557, #591, #592).
fn fork_wait_limit_secs(profile: Option<&std::ffi::OsStr>, emulated_env: Option<&std::ffi::OsStr>, runner_env: Option<&std::ffi::OsStr>) -> u64 {
    if profile.and_then(|p| p.to_str()).is_some_and(|p| p.starts_with("mutants")) {
        8
    } else if profile == Some(std::ffi::OsStr::new("emulated"))
        || emulated_env.is_some_and(|v| !v.is_empty() && v != "0")
        || runner_env.is_some_and(|v| {
            let s = v.to_string_lossy();
            let exe = s.split_whitespace().next().unwrap_or("");
            let name = std::path::Path::new(exe).file_name().and_then(|n| n.to_str()).unwrap_or("");
            matches!(name, "sde" | "sde64") || name.starts_with("qemu-")
        })
    {
        30
    } else {
        8
    }
}

#[test]
fn fork_wait_limit_secs_precedence_and_emulators() {
    use std::ffi::OsStr;
    let s = OsStr::new;
    // Native runs default to 8 s.
    assert_eq!(fork_wait_limit_secs(None, None, None), 8);
    assert_eq!(fork_wait_limit_secs(Some(s("default")), Some(s("")), None), 8);
    assert_eq!(fork_wait_limit_secs(Some(s("default")), Some(s("0")), Some(s("valgrind --tool=memcheck"))), 8);
    // Emulated profile, non-zero BLAKE3_EMULATED, or SDE/QEMU runner selects 30 s.
    assert_eq!(fork_wait_limit_secs(Some(s("emulated")), None, None), 30);
    assert_eq!(fork_wait_limit_secs(None, Some(s("1")), None), 30);
    assert_eq!(fork_wait_limit_secs(None, None, Some(s("/opt/intel/sde64 -spr --"))), 30);
    assert_eq!(fork_wait_limit_secs(None, None, Some(s("sde --"))), 30);
    assert_eq!(fork_wait_limit_secs(None, None, Some(s("/usr/bin/qemu-aarch64"))), 30);
    // Any `mutants*` profile always wins over inherited emulator variables.
    assert_eq!(fork_wait_limit_secs(Some(s("mutants")), Some(s("1")), Some(s("sde64 --"))), 8);
    assert_eq!(fork_wait_limit_secs(Some(s("mutants-map")), Some(s("1")), Some(s("qemu-aarch64"))), 8);
}

/// Forked children entering `acquire_free_group` or `alloc_piece_node`
/// while waiting on work must stop via `lanes::require()` instead of
/// spinning forever (#465).
#[test]
fn forked_child_stops_in_acquire_free_group_and_alloc_piece_node() {
    const ENV: &str = "BLAKE3_PIPELINE_FORK_WAIT_CASE";
    if let Ok(which) = std::env::var(ENV) {
        // Exercise a real multi-worker pool (`threads == 2`) using the
        // calling-thread override so background workers stay unaffected and
        // `Pipeline::drop` runs cleanly after the guard drops.
        crate::initialize_multithreaded(core::num::NonZeroUsize::new(2));
        assert!(crate::lanes::pool_has_workers(), "expected a multi-worker pool for fork wait test");
        let mut p = Pipeline::<u32>::new(Mode::Plain, Limits { messages: 2, rooms: 1 });
        // Mark every group / piece unavailable, then set the calling-thread
        // fork override in this normal un-forked subprocess (no UB from
        // calling allocator or unwinding after a multithreaded fork()).
        if which == "group" {
            for slot in &mut p.assigned_group_epoch {
                *slot = u64::MAX;
            }
        } else {
            while p.free_pieces.pop_front().is_some() {}
        }
        let res = {
            let _fork_guard = crate::lanes::mark_forked_for_test();
            std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
                if which == "group" {
                    let _ = p.acquire_free_group();
                } else {
                    let _ = p.alloc_piece_node(0);
                }
            }))
        };
        // Clear synthetic busy state before any assertion so `Drop` stays clean.
        for slot in &mut p.assigned_group_epoch {
            *slot = 0;
        }
        let fork_panic = match res {
            Err(payload) => {
                let msg = payload.downcast_ref::<&str>().copied().or_else(|| payload.downcast_ref::<std::string::String>().map(|s| s.as_str())).unwrap_or("");
                msg.contains("fork")
            }
            Ok(()) => false,
        };
        assert!(fork_panic, "expected fork panic on {which}");
        return;
    }
    let exe = std::env::current_exe().unwrap();
    let tmp = crate::lanes::TempDir::new("fork-wait");
    let profile = std::env::var_os("NEXTEST_PROFILE");
    let emulated = std::env::var_os("BLAKE3_EMULATED");
    let runner_var = if cfg!(target_arch = "x86_64") {
        Some("CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUNNER")
    } else if cfg!(target_arch = "aarch64") {
        Some("CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_RUNNER")
    } else {
        None
    };
    let runner = runner_var.and_then(std::env::var_os);
    let limit_secs = fork_wait_limit_secs(profile.as_deref(), emulated.as_deref(), runner.as_deref());
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(limit_secs);
    for case in ["group", "piece"] {
        // Redirect stdout and stderr to exclusively created temporary files
        // inside a private 0o700 directory so verbose child output (e.g.
        // `LD_DEBUG=all`) cannot fill a 64 KiB pipe buffer and stall before
        // the parent stops calling `try_wait`.
        let (out_path, out_file) = tmp.create_exclusive(&std::format!("{case}.out"));
        let (err_path, err_file) = tmp.create_exclusive(&std::format!("{case}.err"));
        let mut child = std::process::Command::new(&exe)
            .env(ENV, case)
            .env("RUST_BACKTRACE", "0")
            .args(["--exact", "pipeline::test::forked_child_stops_in_acquire_free_group_and_alloc_piece_node", "--nocapture"])
            .stdout(std::process::Stdio::from(out_file))
            .stderr(std::process::Stdio::from(err_file))
            .spawn()
            .unwrap();
        let mut timed_out = false;
        let status = loop {
            if let Some(status) = child.try_wait().unwrap() {
                break status;
            }
            if std::time::Instant::now() >= deadline {
                timed_out = true;
                let _ = child.kill();
                break child.wait().unwrap();
            }
            std::thread::sleep(std::time::Duration::from_millis(5));
        };
        let stdout = std::fs::read_to_string(&out_path).unwrap_or_default();
        let stderr = std::fs::read_to_string(&err_path).unwrap_or_default();
        assert!(!timed_out, "fork wait exceeded aggregate {limit_secs} s parent deadline while waiting on case {case}\nstdout:\n{stdout}\nstderr:\n{stderr}");
        assert!(status.success() && stdout.contains("1 passed"), "fork wait case {case} failed: status={status:?}\nstdout:\n{stdout}\nstderr:\n{stderr}");
    }
}

#[cfg(not(shuttle))]
#[test]
fn batch_plans_and_non_batch_dispatch_locality_contract() {
    let pinned_two_places = crate::lanes::places::test::init_two_places_and_pin();
    let mut pipe = Pipeline::<u32, Vec<u8>>::new(Mode::Plain, Limits { messages: 4, rooms: 2 });
    let drain_one = |pipe: &mut Pipeline<u32, Vec<u8>>| loop {
        if let Some(ev) = pipe.next_event() {
            return ev;
        }
        block_on(pipe.ready());
    };
    let expect_registered = crate::lanes::pool_has_workers();
    assert_eq!(pipe.source_slot.is_some(), expect_registered, "single Pipeline in a fresh process must register a source slot iff pool has workers");
    let is_registered = expect_registered;

    // Split batch (>= TASK_LEN = 64 KiB) records a BatchPlan when
    // registered, tracks real depths (1, 2) across interleaved short/empty
    // batches, publishes the plan's near hint on every ticket (both 1-ticket
    // and multi-ticket ranges), retires plans and decrements
    // batches_in_flight only on plan-bearing reaps ([1, 1, 1, 0]), and
    // produces exact digests for every distinct message.
    let one_ticket_count = TASK_LEN / 64; // 1,024 x 64 B = 64 KiB (1 ticket)
    let multi_ticket_count = (2 * TASK_LEN) / 64; // 2,048 x 64 B = 128 KiB (2+ tickets)
    let make_batch = |count: usize, seed: u8| {
        let mut b = OwnedBatch::new(64, count);
        for i in 0..count {
            let m = b.message_mut(i);
            let byte = seed.wrapping_add(i as u8);
            m.fill(byte);
            m[1] = (i >> 8) as u8;
        }
        b
    };
    let pub_before_m1 = pipe.storage().slot.get().source.published_count();
    let m1 = block_on(pipe.message(10, None));
    let s1 = m1.slot as usize;
    pipe.batch(m1, make_batch(one_ticket_count, 0), vec![[0u8; OUT_LEN]; one_ticket_count].into_boxed_slice());
    let d1 = pipe.bufs.batch_plans[s1].as_ref().map(|p| p.in_flight);
    let p1_near = pipe.bufs.batch_plans[s1].as_ref().map(|p| p.near());
    let m1_nears = pipe.storage().slot.get().source.published_nears(pub_before_m1);
    let m_short_b = block_on(pipe.message(11, None));
    let s_short = m_short_b.slot as usize;
    pipe.batch(m_short_b, make_batch(4, 3), vec![[0u8; OUT_LEN]; 4].into_boxed_slice());
    let m_empty_b = block_on(pipe.message(12, None));
    let s_empty = m_empty_b.slot as usize;
    pipe.batch(m_empty_b, OwnedBatch::new(64, 0), Box::new([]));
    let pub_before_m2 = pipe.storage().slot.get().source.published_count();
    let m2 = block_on(pipe.message(13, None));
    let s2 = m2.slot as usize;
    pipe.batch(m2, make_batch(multi_ticket_count, 7), vec![[0u8; OUT_LEN]; multi_ticket_count].into_boxed_slice());
    let d2 = pipe.bufs.batch_plans[s2].as_ref().map(|p| p.in_flight);
    let p2_near = pipe.bufs.batch_plans[s2].as_ref().map(|p| p.near());
    let m2_nears = pipe.storage().slot.get().source.published_nears(pub_before_m2);
    let recorded_in_flight = pipe.batches_in_flight;
    assert!(pipe.bufs.batch_plans[s_short].is_none());
    assert!(pipe.bufs.batch_plans[s_empty].is_none());
    if is_registered {
        assert_eq!(d1, Some(1), "first registered split batch must carry depth 1");
        assert_eq!(m1_nears, vec![p1_near.unwrap()], "1024 x 64 B split batch must publish one ticket matching plan");
        assert_eq!(d2, Some(2), "second registered split batch before reap must carry depth 2");
        assert!(m2_nears.len() >= 2, "2048 x 64 B split batch must publish multiple tickets");
        assert!(m2_nears.iter().all(|&n| Some(n) == p2_near), "every published split-batch ticket (head..tail) must match plan");
        assert_eq!(recorded_in_flight, 2);
    } else {
        assert_eq!(recorded_in_flight, 0);
    }
    // Flush the short batch's open group and reap strictly one event at a
    // time via try_reap_one() (without reap_all batching) to verify the
    // exact [1, 1, 1, 0] batches_in_flight progression and per-slot plan retirement.
    pipe.publish_open();
    let expected_after_reap: &[(u32, usize, u8, u32, bool)] =
        &[(10, one_ticket_count, 0, 1, true), (11, 4, 3, 1, true), (12, 0, 0, 1, true), (13, multi_ticket_count, 7, 0, false)];
    for &(expected_tag, expected_count, seed, want_in_flight, s2_plan_live) in expected_after_reap {
        let ev = loop {
            if let Some(ev) = pipe.try_reap_one() {
                break ev;
            }
            if !pipe.storage().slot.get().source.run_waiting_action() {
                std::thread::yield_now();
            }
        };
        let Event::Batch { tag, batch, digests } = ev else { panic!("expected Batch event") };
        assert_eq!(tag, expected_tag);
        assert_eq!(batch.len(), expected_count, "returned batch count for tag {tag}");
        assert_eq!(digests.len(), expected_count, "returned digest count for tag {tag}");
        let want_batch = make_batch(expected_count, seed);
        assert_eq!(batch.bytes(), want_batch.bytes(), "returned batch input bytes must match seed for tag {tag}");
        for (idx, digest) in digests.iter().enumerate() {
            assert_eq!(*digest, *blake3::hash(&want_batch.bytes()[idx * 64..(idx + 1) * 64]).as_bytes());
        }
        if is_registered {
            assert_eq!(pipe.batches_in_flight, want_in_flight, "batches_in_flight after reaping tag {tag}");
            assert!(pipe.bufs.batch_plans[s1].is_none(), "slot s1 plan must retire after tag 10");
            assert_eq!(pipe.bufs.batch_plans[s2].is_some(), s2_plan_live, "slot s2 plan state after reaping tag {tag}");
        }
    }
    assert_eq!(pipe.batches_in_flight, 0);
    assert!(pipe.bufs.batch_plans.iter().all(Option::is_none), "all batch plans must retire after drain");

    // With a deterministic two-place topology and the caller pinned to a
    // staffed place, verify (1) a 128 KiB split batch advances ONLY the
    // `PlaceKind::PipelineBatch` row at its expected size class in the TLS
    // learner table, and (2) ten trials of BOTH 1-ticket (1,024 x 64 B) and
    // multi-ticket (2,048 x 64 B) split batches publish Near on every ticket.
    if is_registered && pinned_two_places {
        let want_kind = PlaceKind::PipelineBatch as usize;
        let want_class = crate::lanes::places::test::size_class(multi_ticket_count * 64);
        let jobs_before = crate::lanes::places::test::learned_jobs();
        let m_row = block_on(pipe.message(19, None));
        pipe.batch(m_row, make_batch(multi_ticket_count, 9), vec![[0u8; OUT_LEN]; multi_ticket_count].into_boxed_slice());
        let _ = drain_one(&mut pipe);
        let jobs_after = crate::lanes::places::test::learned_jobs();
        for k in 0..jobs_before.len() {
            for c in 0..jobs_before[k].len() {
                if k == want_kind && c == want_class {
                    assert_eq!(jobs_after[k][c], jobs_before[k][c] + 1, "PipelineBatch learner cell ({k},{c}) must advance by 1");
                } else {
                    assert_eq!(jobs_after[k][c], jobs_before[k][c], "non-target learner cell ({k},{c}) must not advance");
                }
            }
        }

        for (label, count, want_multi) in [("one-ticket", one_ticket_count, false), ("multi-ticket", multi_ticket_count, true)] {
            let mut saw_near = false;
            for i in 0..10u32 {
                let before = pipe.storage().slot.get().source.published_count();
                let m = block_on(pipe.message(20 + i + if want_multi { 100 } else { 0 }, None));
                let s = m.slot as usize;
                pipe.batch(m, make_batch(count, i as u8), vec![[0u8; OUT_LEN]; count].into_boxed_slice());
                let want_near = pipe.bufs.batch_plans[s].as_ref().expect("registered split plan").near();
                let nears = pipe.storage().slot.get().source.published_nears(before);
                if want_multi {
                    assert!(nears.len() >= 2, "{label} trial {i} must publish >= 2 tickets");
                } else {
                    assert_eq!(nears.len(), 1, "{label} trial {i} must publish exactly 1 ticket");
                }
                assert!(nears.iter().all(|&n| n == want_near), "every published ticket on {label} trial {i} must match plan.near()");
                saw_near |= want_near;
                let _ = drain_one(&mut pipe);
            }
            assert!(saw_near, "ten {label} split-batch trials on a pinned staffed place must publish Near");
        }
    }

    // Short group (KIND_GROUP), full room piece (KIND_ROOM_PIECE), and
    // split non-batch owned message (128 KiB) never set batch_plans and
    // never mark their queued actions near.
    let before = pipe.storage().slot.get().source.published_count();
    let mut m_short = block_on(pipe.message(2, Some(64)));
    let mut room = block_on(pipe.room());
    room.bytes_mut()[..64].fill(0x33);
    pipe.commit(&mut m_short, &mut room, 64);
    drop(room);
    pipe.end(m_short);
    pipe.publish_open();
    let short_nears = pipe.storage().slot.get().source.published_nears(before);
    let _ = drain_one(&mut pipe);
    if is_registered {
        assert_eq!(short_nears, vec![false]);
    }
    assert_eq!(pipe.batches_in_flight, 0);

    let before = pipe.storage().slot.get().source.published_count();
    let mut m_room = block_on(pipe.message(3, Some((ROOM_LEN * 2) as u64)));
    let mut r1 = block_on(pipe.room());
    r1.bytes_mut().fill(0x44);
    pipe.commit(&mut m_room, &mut r1, ROOM_LEN);
    drop(r1);
    let room_nears = pipe.storage().slot.get().source.published_nears(before);
    let mut r2 = block_on(pipe.room());
    r2.bytes_mut().fill(0x55);
    pipe.commit(&mut m_room, &mut r2, ROOM_LEN);
    drop(r2);
    pipe.end(m_room);
    let _ = drain_one(&mut pipe);
    if is_registered {
        assert_eq!(room_nears, vec![false]);
    }
    assert_eq!(pipe.batches_in_flight, 0);

    let before = pipe.storage().slot.get().source.published_count();
    let m_owned = block_on(pipe.message(4, Some((TASK_LEN * 2) as u64)));
    pipe.owned(m_owned, vec![0x66u8; TASK_LEN * 2]);
    let owned_nears = pipe.storage().slot.get().source.published_nears(before);
    let _ = drain_one(&mut pipe);
    if is_registered {
        assert!(owned_nears.len() >= 2 && owned_nears.iter().all(|&n| !n));
    }
    assert_eq!(pipe.batches_in_flight, 0);
}

#[test]
fn custom_mode_reuse_across_groups_and_pipelines_leaves_default_clean() {
    crate::initialize_multithreaded(core::num::NonZeroUsize::new(2));
    let key = [0x42u8; 32];
    let limits = Limits { messages: 8, rooms: 4 };
    let short_data = [0x19u8; 128];
    let long_data = vec![0x7Au8; TASK_LEN * 2 + 17];
    let want_plain_short = blake3::hash(&short_data);
    let want_keyed_short = blake3::keyed_hash(&key, &short_data);
    let want_plain_long = blake3::hash(&long_data);
    let want_keyed_long = blake3::keyed_hash(&key, &long_data);

    let mut p1 = Pipeline::<u32, Vec<u8>>::new(Mode::Plain, limits);
    let m_ab = block_on(p1.message_with(Mode::Plain, 0, Some(64)));
    p1.abort(m_ab);
    let Event::Aborted { .. } = drain_all(&mut p1, 1).pop().unwrap() else { panic!("expected Aborted") };

    // Full lap of `group_count` keyed shorts followed by `group_count`
    // default shorts ensures every physical group transitions custom -> default live.
    let groups = p1.group_count;
    for r in 0..groups {
        let e_before = p1.next_group_epoch;
        let m_custom = block_on(p1.message_with(Mode::Keyed(&key), r as u32, Some(short_data.len() as u64)));
        p1.owned(m_custom, short_data.to_vec());
        assert_eq!(p1.next_group_epoch, e_before + 1, "custom short message must open a group");
        let Event::Hashed { hash, .. } = drain_all(&mut p1, 1).pop().unwrap() else { panic!("expected Hashed") };
        assert_eq!(hash.as_bytes(), want_keyed_short.as_bytes(), "custom short group lap {r}");
    }
    for r in 0..groups {
        let m_plain = block_on(p1.message(100 + r as u32, Some(short_data.len() as u64)));
        p1.owned(m_plain, short_data.to_vec());
        let Event::Hashed { hash, .. } = drain_all(&mut p1, 1).pop().unwrap() else { panic!("expected Hashed") };
        assert_eq!(hash.as_bytes(), want_plain_short.as_bytes(), "plain short after custom group lap {r}");
    }
    // Keyed-default pipeline: slot 0 explicit Plain -> drain -> cycle slot 1 ->
    // submit default slot 0 + explicit Plain slot 1 before draining (catches
    // stale owner slot provenance); also verify two explicit Plain shorts share one group.
    {
        let mut pk = Pipeline::<u32, Vec<u8>>::new(Mode::Keyed(&key), Limits { messages: 2, rooms: 0 });
        let m0 = block_on(pk.message_with(Mode::Plain, 1, Some(64)));
        pk.owned(m0, short_data.to_vec());
        let Event::Hashed { hash, .. } = drain_all(&mut pk, 1).pop().unwrap() else { panic!("expected Hashed") };
        assert_eq!(hash.as_bytes(), want_plain_short.as_bytes());
        let m1 = block_on(pk.message(2, Some(64)));
        pk.abort(m1);
        let _ = drain_all(&mut pk, 1);

        let m_def = block_on(pk.message(3, Some(64)));
        let m_exp = block_on(pk.message_with(Mode::Plain, 4, Some(64)));
        pk.owned(m_def, short_data.to_vec());
        pk.owned(m_exp, short_data.to_vec());
        let evs = drain_all(&mut pk, 2);
        let Event::Hashed { tag: 3, hash: h_def, .. } = &evs[0] else { panic!("expected default tag 3") };
        let Event::Hashed { tag: 4, hash: h_exp, .. } = &evs[1] else { panic!("expected plain tag 4") };
        assert_eq!(h_def.as_bytes(), want_keyed_short.as_bytes(), "reused slot 0 default must stay keyed");
        assert_eq!(h_exp.as_bytes(), want_plain_short.as_bytes(), "slot 1 explicit Plain must stay plain");

        // Two consecutive explicit Plain shorts share one group (one epoch advance).
        let e0 = pk.next_group_epoch;
        let p_a = block_on(pk.message_with(Mode::Plain, 5, Some(64)));
        let p_b = block_on(pk.message_with(Mode::Plain, 6, Some(64)));
        pk.owned(p_a, short_data.to_vec());
        pk.owned(p_b, short_data.to_vec());
        assert_eq!(pk.next_group_epoch, e0 + 1, "two explicit Plain shorts must share one group");
        for ev in drain_all(&mut pk, 2) {
            let Event::Hashed { hash, .. } = ev else { panic!("expected Hashed") };
            assert_eq!(hash.as_bytes(), want_plain_short.as_bytes());
        }

        // Open-group transition (`Plain -> Default`) on a 4-slot
        // keyed-default pipeline: keep both explicit Plain messages active
        // while pushing two consecutive Default (Keyed) shorts so
        // `push_member` flushes the incompatible Plain group and coalesces
        // the two Default shorts into one group (distinct from physical
        // slot reuse checked in the 2-slot case above).
        let mut pk4 = Pipeline::<u32, Vec<u8>>::new(Mode::Keyed(&key), Limits { messages: 4, rooms: 2 });
        let e4 = pk4.next_group_epoch;
        let pa4 = block_on(pk4.message_with(Mode::Plain, 15, Some(64)));
        let pb4 = block_on(pk4.message_with(Mode::Plain, 16, Some(64)));
        let da4 = block_on(pk4.message(17, Some(64)));
        let db4 = block_on(pk4.message(18, Some(64)));
        pk4.owned(pa4, short_data.to_vec());
        pk4.owned(pb4, short_data.to_vec());
        assert_eq!(pk4.next_group_epoch, e4 + 1, "two explicit Plain shorts must share one group");
        assert!(pk4.open_group.is_some(), "Plain group must still be open before Default push");
        assert_ne!(pk4.local_custom_slot, NONE, "open Plain group must hold override representative");
        pk4.owned(da4, short_data.to_vec());
        assert_eq!(pk4.next_group_epoch, e4 + 2, "Default short after open Plain group must flush Plain and open Default group");
        assert!(pk4.open_group.is_some(), "Default group must remain open after first Default short");
        assert_eq!(pk4.local_custom_slot, NONE, "open Default group must hold NONE representative");
        pk4.owned(db4, short_data.to_vec());
        assert_eq!(pk4.next_group_epoch, e4 + 2, "second Default short must coalesce into open Default group");
        let events = drain_all(&mut pk4, 4);
        for (idx, ev) in events.into_iter().enumerate() {
            let Event::Hashed { hash, .. } = ev else { panic!("expected Hashed") };
            let want = if idx < 2 { &want_plain_short } else { &want_keyed_short };
            assert_eq!(hash.as_bytes(), want.as_bytes(), "4-slot Plain->Default event {idx}");
        }
    }

    // Exercise custom multi-piece path on every slot, then reuse every slot
    // with default-mode multi-piece messages inside the same pipeline.
    for i in 0..limits.messages {
        let m_long_custom = block_on(p1.message_with(Mode::Keyed(&key), 900 + i as u32, Some(long_data.len() as u64)));
        p1.owned(m_long_custom, long_data.clone());
        let Event::Hashed { hash, .. } = drain_all(&mut p1, 1).pop().unwrap() else { panic!("expected Hashed") };
        assert_eq!(hash.as_bytes(), want_keyed_long.as_bytes(), "custom long slot {i}");
    }
    for i in 0..limits.messages {
        let m_long_plain = block_on(p1.message(950 + i as u32, Some(long_data.len() as u64)));
        p1.owned(m_long_plain, long_data.clone());
        let Event::Hashed { hash, .. } = drain_all(&mut p1, 1).pop().unwrap() else { panic!("expected Hashed") };
        assert_eq!(hash.as_bytes(), want_plain_long.as_bytes(), "reused slot plain long {i}");
    }
    // Leave an open override aborted before drop (unreaped); reusing
    // PipeSlot on a fresh Pipeline must leave default messages untouched by
    // prior override trees because actions carry their own override bits.
    let m_drop = block_on(p1.message_with(Mode::Keyed(&key), 999, Some(64)));
    p1.abort(m_drop);
    let slot_ptr: *const PipeSlot = p1.pipe_slot;
    drop(p1);

    let mut p2 = Pipeline::<u32, Vec<u8>>::new(Mode::Plain, limits);
    assert!(core::ptr::eq(p2.pipe_slot, slot_ptr), "expected reused PipeSlot");
    for i in 0..limits.messages * 2 {
        let m = block_on(p2.message(i as u32, Some(short_data.len() as u64)));
        p2.owned(m, short_data.to_vec());
        let Event::Hashed { hash, .. } = drain_all(&mut p2, 1).pop().unwrap() else { panic!("expected Hashed") };
        assert_eq!(hash.as_bytes(), want_plain_short.as_bytes(), "reused pipeline short {i}");
    }
    for i in 0..limits.messages {
        let m = block_on(p2.message(100 + i as u32, Some(long_data.len() as u64)));
        p2.owned(m, long_data.clone());
        let Event::Hashed { hash, .. } = drain_all(&mut p2, 1).pop().unwrap() else { panic!("expected Hashed") };
        assert_eq!(hash.as_bytes(), want_plain_long.as_bytes(), "reused pipeline long {i}");
    }
}

#[test]
fn room_future_polled_after_completion_panics_on_fast_and_slow_paths() {
    crate::initialize_multithreaded(core::num::NonZeroUsize::new(1));
    let mut pipe = Pipeline::<u32>::new(Mode::Plain, Limits { messages: 2, rooms: 2 });
    let waker = core::task::Waker::noop();
    let mut cx = Context::from_waker(waker);

    // 1. Fast path (`pop_cached_room`): poll to Ready, then verify repoll
    // panics without taking the second free room.
    let r0 = {
        let mut fut = core::pin::pin!(pipe.room());
        let Poll::Ready(r) = fut.as_mut().poll(&mut cx) else { panic!("cached room ready immediately") };
        let err = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
            let _ = fut.as_mut().poll(&mut cx);
        }));
        assert!(err.is_err(), "repolling completed fast-path RoomFut must panic");
        r
    };
    assert_eq!(pipe.local_free_rooms.len(), 1, "repoll must not lease a second room");

    // 2. Slow path (`poll_room` -> Pending -> Ready): exhaust both rooms,
    // poll once to Pending, drop `r0`, poll to Ready, then verify repoll panics.
    let r1 = block_on(pipe.room());
    let r_slow = {
        let mut fut = core::pin::pin!(pipe.room());
        assert!(fut.as_mut().poll(&mut cx).is_pending(), "all rooms held: slow path returns Pending");
        drop(r0);
        let Poll::Ready(r) = fut.as_mut().poll(&mut cx) else { panic!("released room ready on slow path") };
        let err = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
            let _ = fut.as_mut().poll(&mut cx);
        }));
        assert!(err.is_err(), "repolling completed slow-path RoomFut must panic");
        r
    };
    drop(r_slow);
    drop(r1);
}

#[test]
fn piece_slots_tracks_active_multi_room_slots_in_o1_and_reclaims_in_alloc_piece_node() {
    crate::initialize_multithreaded(core::num::NonZeroUsize::new(1));
    // 0. Zero-room pipelines reserve no piece_slots capacity (#465).
    let zero_rooms = Pipeline::<u32>::new(Mode::Plain, Limits { messages: 8, rooms: 0 });
    assert_eq!(zero_rooms.piece_slots.capacity(), 0);
    drop(zero_rooms);

    // 1. Verify O(1) push and swap-remove position updates on sparse,
    // non-zero slot IDs [2, 4, 6] (with non-room placeholders occupying
    // slots 0, 1, 3, 5), exercising middle-slot abort and head/tail ends
    // without leaving stale indices or reallocating.
    let mut pipe = Pipeline::<u32>::new(Mode::Plain, Limits { messages: 8, rooms: 4 });
    let initial_cap = pipe.piece_slots.capacity();
    assert_eq!(initial_cap, 8);
    assert!(pipe.piece_slots.is_empty());
    let pad0 = block_on(pipe.message(100, None));
    let pad1 = block_on(pipe.message(101, None));
    let mut m2 = block_on(pipe.message(2, None));
    let pad3 = block_on(pipe.message(103, None));
    let mut m4 = block_on(pipe.message(4, None));
    let pad5 = block_on(pipe.message(105, None));
    let mut m6 = block_on(pipe.message(6, None));
    assert_eq!([m2.slot, m4.slot, m6.slot], [2, 4, 6]);
    let mut d2 = Vec::new();
    let mut d6 = Vec::new();
    for (m, fill, buf) in [(&mut m2, 0x22u8, Some(&mut d2)), (&mut m4, 0x44u8, None), (&mut m6, 0x66u8, Some(&mut d6))] {
        let mut r = block_on(pipe.room());
        r.bytes_mut().fill(fill);
        if let Some(out) = buf {
            out.extend_from_slice(r.bytes_mut());
        }
        pipe.commit(m, &mut r, ROOM_LEN);
        drop(r);
    }
    assert_eq!(pipe.piece_slots, [2, 4, 6]);
    assert_eq!([pipe.room_streams[2].piece_slot_pos, pipe.room_streams[4].piece_slot_pos, pipe.room_streams[6].piece_slot_pos], [0, 1, 2]);
    for empty_slot in [0usize, 1, 3, 5, 7] {
        assert_eq!(pipe.room_streams[empty_slot].piece_slot_pos, NONE);
    }
    assert_eq!(pipe.piece_slots.capacity(), initial_cap, "piece_slots must not reallocate");

    // Abort the middle active slot (slot 4 at index 1): swap_remove moves
    // slot 6 into index 1 and updates slot 6's piece_slot_pos to 1.
    pipe.abort(m4);
    assert_eq!(pipe.piece_slots, [2, 6]);
    assert_eq!(pipe.room_streams[4].piece_slot_pos, NONE);
    assert_eq!(pipe.room_streams[2].piece_slot_pos, 0);
    assert_eq!(pipe.room_streams[6].piece_slot_pos, 1);

    // End slot 2 (index 0): swap_remove moves slot 6 into index 0.
    pipe.end(m2);
    let (tag2, hash2) = loop {
        if let Some(Event::Hashed { tag, hash, .. }) = pipe.next_event() {
            break (tag, hash);
        }
        block_on(pipe.ready());
    };
    assert_eq!((tag2, *hash2.as_bytes()), (2, *blake3::hash(&d2).as_bytes()));
    assert_eq!(pipe.piece_slots, [6]);
    assert_eq!(pipe.room_streams[2].piece_slot_pos, NONE);
    assert_eq!(pipe.room_streams[6].piece_slot_pos, 0);

    // End slot 6 last: piece_slots returns empty.
    pipe.end(m6);
    let (tag6, hash6) = loop {
        if let Some(Event::Hashed { tag, hash, .. }) = pipe.next_event() {
            break (tag, hash);
        }
        block_on(pipe.ready());
    };
    assert_eq!((tag6, *hash6.as_bytes()), (6, *blake3::hash(&d6).as_bytes()));
    assert!(pipe.piece_slots.is_empty());
    assert_eq!(pipe.room_streams[6].piece_slot_pos, NONE);
    for pad in [pad0, pad1, pad3, pad5] {
        pipe.abort(pad);
    }

    // 2. Exhaust `free_pieces` while sparse slot 5 holds finished foldable
    // pieces on a 64-message pipeline, and slot 1 also holds a finished
    // foldable stream temporarily detached from `piece_slots`: `alloc_piece_node`
    // must scan only `piece_slots` (reclaiming slot 5 without touching slot 1,
    // catching both a revert to a full 0..m scan and an `idx` vs `piece_slots[idx]`
    // mix-up), then produce official `blake3::hash` digests for every message.
    let mut p2 = Pipeline::<u32>::new(Mode::Plain, Limits { messages: 64, rooms: 2 });
    let pad0 = block_on(p2.message(200, None));
    let mut m_untracked = block_on(p2.message(30, None));
    let pads_mid: Vec<_> = (2..5).map(|i| block_on(p2.message(200 + i, None))).collect();
    let mut m_a = block_on(p2.message(10, None));
    let pad6 = block_on(p2.message(206, None));
    let mut m_b = block_on(p2.message(20, None));
    assert_eq!((m_untracked.slot, m_a.slot, m_b.slot), (1, 5, 7));

    let mut data_u = Vec::new();
    let mut ru0 = block_on(p2.room());
    ru0.bytes_mut().fill(0x30);
    data_u.extend_from_slice(ru0.bytes_mut());
    p2.commit(&mut m_untracked, &mut ru0, ROOM_LEN);
    drop(ru0);
    let pu0 = p2.room_streams[1].head_piece as usize;
    p2.storage().pieces[pu0].done.store(false, Ordering::SeqCst);
    let mut ru1 = block_on(p2.room());
    ru1.bytes_mut().fill(0x31);
    data_u.extend_from_slice(ru1.bytes_mut());
    p2.commit(&mut m_untracked, &mut ru1, ROOM_LEN);
    drop(ru1);
    assert_ne!(p2.room_streams[1].head_piece, p2.room_streams[1].tail_piece, "slot 1 holds two pieces");
    p2.storage().pieces[pu0].done.store(true, Ordering::SeqCst);

    let mut data_a = Vec::new();
    // Commit 2 full rooms to `m_a` (slot 5), keeping piece 0's `done` bit
    // clear across the second commit (matching the multi-worker case where
    // a worker is still hashing piece 0 when piece 1 is submitted), then
    // mark piece 0 done so slot 5 holds two finished pieces (`head != tail`).
    let mut r0 = block_on(p2.room());
    r0.bytes_mut().fill(0x10);
    data_a.extend_from_slice(r0.bytes_mut());
    p2.commit(&mut m_a, &mut r0, ROOM_LEN);
    drop(r0);
    let p0 = p2.room_streams[5].head_piece as usize;
    p2.storage().pieces[p0].done.store(false, Ordering::SeqCst);

    let mut r1 = block_on(p2.room());
    r1.bytes_mut().fill(0x11);
    data_a.extend_from_slice(r1.bytes_mut());
    p2.commit(&mut m_a, &mut r1, ROOM_LEN);
    drop(r1);
    assert_ne!(p2.room_streams[5].head_piece, p2.room_streams[5].tail_piece, "m_a holds two pieces");
    p2.storage().pieces[p0].done.store(true, Ordering::SeqCst);

    // Temporarily detach slot 1 from `piece_slots` (leaving only [5]) and
    // park all remaining free piece nodes so `m_b`'s commit forces
    // `alloc_piece_node` to reclaim strictly through `piece_slots`.
    assert_eq!(p2.piece_slots, [1, 5]);
    p2.piece_slots.swap_remove(0);
    p2.room_streams[5].piece_slot_pos = 0;
    p2.room_streams[1].piece_slot_pos = NONE;
    let mut parked_nodes = Vec::new();
    while let Some(node) = p2.free_pieces.pop_front() {
        parked_nodes.push(node);
    }
    assert!(p2.free_pieces.is_empty());
    assert_eq!(p2.piece_slots, [5]);

    let mut data_b = Vec::new();
    let mut r = block_on(p2.room());
    r.bytes_mut().fill(0x77);
    data_b.extend_from_slice(r.bytes_mut());
    p2.commit(&mut m_b, &mut r, ROOM_LEN);
    drop(r);
    assert_ne!(p2.room_streams[1].head_piece, p2.room_streams[1].tail_piece, "untracked lower slot 1 must not be scanned");
    assert_eq!(p2.room_streams[5].head_piece, p2.room_streams[5].tail_piece, "tracked sparse slot 5 piece p0 reclaimed");
    assert_eq!(p2.piece_slots, [5, 7]);
    assert_eq!([p2.room_streams[5].piece_slot_pos, p2.room_streams[7].piece_slot_pos], [0, 1]);

    // Re-attach slot 1 to `piece_slots` before finishing all messages.
    p2.room_streams[1].piece_slot_pos = 2;
    p2.piece_slots.push(1);
    for node in parked_nodes {
        p2.free_pieces.push_back(node);
    }
    p2.end(m_untracked);
    p2.end(m_a);
    p2.end(m_b);
    let mut got = Vec::new();
    while got.len() < 3 {
        if let Some(Event::Hashed { tag, hash, .. }) = p2.next_event() {
            got.push((tag, *hash.as_bytes()));
        } else {
            block_on(p2.ready());
        }
    }
    assert_eq!(got, [(30, *blake3::hash(&data_u).as_bytes()), (10, *blake3::hash(&data_a).as_bytes()), (20, *blake3::hash(&data_b).as_bytes())]);
    assert!(p2.piece_slots.is_empty());
    p2.abort(pad0);
    for pad in pads_mid {
        p2.abort(pad);
    }
    p2.abort(pad6);
}

#[test]
fn test_pipeline_length_hint_64k_fast_path_and_lying_hints() {
    crate::initialize_multithreaded(None);
    let mut p: Pipeline<u32> = Pipeline::new(Mode::Plain, Limits { messages: 4, rooms: 4 });

    // 1. Accurate `Some(ROOM_LEN)` hint takes `OpenShort` -> `WaitSingle` (skipping PieceNode / WaitRoomMulti).
    let data64: Vec<u8> = (0..ROOM_LEN).map(|i| (i.wrapping_mul(31) ^ (i >> 5)) as u8).collect();
    let mut m = block_on(p.message(1, Some(ROOM_LEN as u64)));
    let slot = m.slot as usize;
    let mut r = block_on(p.room());
    r.bytes_mut().copy_from_slice(&data64);
    p.commit(&mut m, &mut r, ROOM_LEN);
    drop(r);
    assert!(matches!(p.slots[slot].kind, SlotKind::OpenShort { len, .. } if len as usize == ROOM_LEN));
    p.end(m);
    assert!(matches!(p.slots[slot].kind, SlotKind::WaitSingle { .. }));
    let ev = loop {
        if let Some(ev) = p.next_event() {
            break ev;
        }
        block_on(p.ready());
    };
    let Event::Hashed { tag: 1, hash, .. } = ev else { panic!("expected Hashed(1)") };
    assert_eq!(*hash.as_bytes(), *blake3::hash(&data64).as_bytes());

    // 2. Lying `Some(ROOM_LEN)` followed by a second commit (128 KiB and 64 KiB + 123 B and 64 KiB + 0 B).
    for tail_len in [ROOM_LEN, 123, 0] {
        let mut full = data64.clone();
        let tail: Vec<u8> = (0..tail_len).map(|i| (i.wrapping_mul(19) ^ 0x3c) as u8).collect();
        full.extend_from_slice(&tail);
        let mut m = block_on(p.message(2, Some(ROOM_LEN as u64)));
        let mut r1 = block_on(p.room());
        r1.bytes_mut().copy_from_slice(&data64);
        p.commit(&mut m, &mut r1, ROOM_LEN);
        drop(r1);
        let mut r2 = block_on(p.room());
        r2.bytes_mut()[..tail_len].copy_from_slice(&tail);
        p.commit(&mut m, &mut r2, tail_len);
        drop(r2);
        p.end(m);
        let ev = loop {
            if let Some(ev) = p.next_event() {
                break ev;
            }
            block_on(p.ready());
        };
        let Event::Hashed { tag: 2, hash, .. } = ev else { panic!("expected Hashed(2)") };
        assert_eq!(*hash.as_bytes(), *blake3::hash(&full).as_bytes(), "tail_len={tail_len}");
    }

    // 3. Lying `Some(ROOM_LEN)` under `rooms == 1` forces `flush_sealed_short_rooms` to promote cleanly without deadlock.
    let mut p1: Pipeline<u32> = Pipeline::new(Mode::Plain, Limits { messages: 2, rooms: 1 });
    let mut full128 = data64.clone();
    let data64_b: Vec<u8> = (0..ROOM_LEN).map(|i| (i.wrapping_mul(41) ^ 0xaa) as u8).collect();
    full128.extend_from_slice(&data64_b);
    let mut m = block_on(p1.message(3, Some(ROOM_LEN as u64)));
    let mut r1 = block_on(p1.room());
    r1.bytes_mut().copy_from_slice(&data64);
    p1.commit(&mut m, &mut r1, ROOM_LEN);
    drop(r1);
    let mut r2 = block_on(p1.room());
    r2.bytes_mut().copy_from_slice(&data64_b);
    p1.commit(&mut m, &mut r2, ROOM_LEN);
    drop(r2);
    p1.end(m);
    let ev = loop {
        if let Some(ev) = p1.next_event() {
            break ev;
        }
        block_on(p1.ready());
    };
    let Event::Hashed { tag: 3, hash, .. } = ev else { panic!("expected Hashed(3)") };
    assert_eq!(*hash.as_bytes(), *blake3::hash(&full128).as_bytes());

    // 4. Abort & keyed mode with `Some(ROOM_LEN)` release room credits and match reference.
    let mut m_ab = block_on(p1.message(4, Some(ROOM_LEN as u64)));
    let mut r_ab = block_on(p1.room());
    r_ab.bytes_mut().copy_from_slice(&data64);
    p1.commit(&mut m_ab, &mut r_ab, ROOM_LEN);
    drop(r_ab);
    p1.abort(m_ab);
    let ev = loop {
        if let Some(ev) = p1.next_event() {
            break ev;
        }
        block_on(p1.ready());
    };
    assert!(matches!(ev, Event::Aborted { tag: 4, .. }));

    let key = [0x5au8; 32];
    let mut m_k = block_on(p1.message_with(Mode::Keyed(&key), 5, Some(ROOM_LEN as u64)));
    let mut r_k = block_on(p1.room());
    r_k.bytes_mut().copy_from_slice(&data64);
    p1.commit(&mut m_k, &mut r_k, ROOM_LEN);
    drop(r_k);
    p1.end(m_k);
    let ev = loop {
        if let Some(ev) = p1.next_event() {
            break ev;
        }
        block_on(p1.ready());
    };
    let Event::Hashed { tag: 5, hash, .. } = ev else { panic!("expected Hashed(5)") };
    assert_eq!(*hash.as_bytes(), *blake3::keyed_hash(&key, &data64).as_bytes());
}

#[test]
fn completed_wait_future_clears_registered_waker_before_ready() {
    use std::sync::Arc;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::task::{Context, Poll, Wake, Waker};

    struct CountingWaker(AtomicUsize);
    impl Wake for CountingWaker {
        fn wake(self: Arc<Self>) {
            self.0.fetch_add(1, Ordering::SeqCst);
        }
        fn wake_by_ref(self: &Arc<Self>) {
            self.0.fetch_add(1, Ordering::SeqCst);
        }
    }

    let mut pipe = Pipeline::<u32>::new(Mode::Plain, Limits { messages: 1, rooms: 1 });
    let first_room = block_on(pipe.room());

    let counter = Arc::new(CountingWaker(AtomicUsize::new(0)));
    let waker = Waker::from(Arc::clone(&counter));
    let mut cx = Context::from_waker(&waker);

    let second_room = {
        let mut fut = std::pin::pin!(pipe.room());
        assert!(matches!(fut.as_mut().poll(&mut cx), Poll::Pending), "room future must pend while sole room is held");
        drop(first_room);
        assert_eq!(counter.0.load(Ordering::SeqCst), 1, "dropping held room wakes pending future once");
        match fut.as_mut().poll(&mut cx) {
            Poll::Ready(r) => r,
            Poll::Pending => panic!("room future must be ready after held room was dropped"),
        }
    };

    // Dropping the newly acquired room after the wait future completed must
    // NOT spuriously wake the completed future's stale waker.
    drop(second_room);
    assert_eq!(counter.0.load(Ordering::SeqCst), 1, "completed WaitFut must not leave a stale waker registered");
}

#[test]
fn finish_multi_slot_dispatches_batch_and_slice_from_desc_kind() {
    // Compile-time check that the redundant `is_batch` parameter is gone.
    let _: fn(&PipeStorage, usize, usize, bool, bool) -> *const AtomicUsize = PipeStorage::run_multi_piece;
    let _: fn(&PipeStorage, usize, bool) -> (&'static WakerSlot, *const AtomicBool, Option<(&'static AtomicU64, u64)>) = PipeStorage::finish_multi_slot;

    let mut pipe = Pipeline::<u32, Vec<u8>>::new(Mode::Plain, Limits { messages: 2, rooms: 0 });
    let slice_data: Vec<u8> = (0..512 * 1024).map(|i| (i * 31 + 7) as u8).collect();
    let m_slice = block_on(pipe.message(1, None));
    pipe.owned(m_slice, slice_data.clone());

    let mut batch = OwnedBatch::new(64, 256);
    for i in 0..256usize {
        batch.message_mut(i).fill(i as u8);
    }
    let m_batch = block_on(pipe.message(2, None));
    pipe.batch(m_batch, batch, vec![[0u8; OUT_LEN]; 256].into_boxed_slice());

    let mut saw_slice = false;
    let mut saw_batch = false;
    while !(saw_slice && saw_batch) {
        if let Some(ev) = pipe.next_event() {
            match ev {
                Event::Hashed { tag: 1, hash, .. } => {
                    assert_eq!(*hash.as_bytes(), *blake3::hash(&slice_data).as_bytes());
                    saw_slice = true;
                }
                Event::Batch { tag: 2, digests, .. } => {
                    assert_eq!(digests.len(), 256);
                    for (i, d) in digests.iter().enumerate() {
                        assert_eq!(d, blake3::hash(&[i as u8; 64]).as_bytes());
                    }
                    saw_batch = true;
                }
                _ => panic!("unexpected Pipeline event"),
            }
        } else {
            block_on(pipe.ready());
        }
    }
}
