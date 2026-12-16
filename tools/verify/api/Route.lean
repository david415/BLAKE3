import HashAll

/-! AArch64 serial entry points. The first phase for a raw context is
    not a cold call. It uses the ordinary chunk shim even below 1 KiB,
    and the same concrete tree adapter for longer inputs. -/
open Aeneas Aeneas.Std Result actual_api OneBlock Walk Checked
namespace Serial
open tree.PlatformKernels.Insts

/-- No unrolled chunk, pair or unrolled parent premise for either serial
    route. The choice of platform returned by the turn is unrestricted. -/
structure Lower (h : Runtime) (b : Pending) (r : RootCalls) : Prop where
  ready : Ready h
  turns : HashAll.Available r
  ordinary : C1 h
  scalar : ChunkKernel.Calls r false
  batches : ∀ k stop, Batches (@Blake3_servil_coreTreeKernels h b r)
    k (Backend.width k.platform) (Backend.domain k) stop

def Prefetch (h : Runtime) : Prop := ∀ n p, 1025 ≤ n.val ∧ n.val < 65536 → h.prefetch n p false = ok ()

/-- Witness for the joint convenience/throughput statement. -/
theorem realized (p : platform.Platform) :
    ∃ h b r, h.detect = ok p ∧ Lower h b r ∧ Prefetch h ∧ HashAll.Inputs h b r := by
  obtain ⟨h,b,r,det,laws,scalar⟩ := HashAll.realized p
  let h' : Runtime := { h with prefetch := fun _ _ _ => ok () }
  refine ⟨h',b,r,det,⟨laws.ready,laws.turns,laws.ordinary,scalar,?_⟩,fun _ _ _ => rfl,
    ⟨laws.ready,laws.unrolled,laws.pairs,laws.parent,laws.turns,laws.ordinary,?_⟩⟩
  all_goals exact laws.batch

private theorem bounds : (CHUNK_LEN + 1#usize = ok 1025#usize ∧
    Usize.wrapping_add CHUNK_LEN 1#usize = 1025#usize) ∧ PREFETCH_BELOW = ok 65536#usize := by
  obtain ⟨i,add,v⟩ := Walk.plus CHUNK_LEN 1#usize (Walk.small (by rw [CHUNK_LEN,lit,lit]; decide))
  have z : i = 1025#usize := UScalar.eq_of_val_eq (by rw [v,CHUNK_LEN,lit,lit,lit])
  obtain ⟨j,prod,w⟩ := Walk.limit 64#usize (by decide)
  have e : j = 65536#usize := UScalar.eq_of_val_eq w
  rw [CHUNK_LEN] at prod
  rw [PREFETCH_BELOW,prod.1,e,← z]; exact ⟨add,rfl⟩

private theorem test (n : Usize) :
    core.ops.range.Range.contains core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize
      ⟨1025#usize,65536#usize⟩ n = ok (decide (1025 ≤ n.val ∧ n.val < 65536)) := by
  by_cases pos : 1025 ≤ n.val <;>
    simp [core.ops.range.Range.contains,liftFun2,core.cmp.impls.PartialOrdUsize.le,
      core.cmp.impls.PartialOrdUsize.lt,pos]

variable [host : Runtime] [pending : Pending] [hot : RootCalls]

/-- Check the 16 KiB request bit, both ends of the prefetch interval,
    the cold flag, service failure and use of the *returned* turn. -/
theorem route (p : platform.Platform) (x : Input) (key : CV) (f : U8) (cold : Bool) :
    hash_serial_from p x key f cold = Std.bind (platform.Sme2Turn.take p (decide (16384 ≤ x.val.length))) fun token => (do
      if cold then
        if 1025 ≤ x.val.length ∧ x.val.length < 65536 then host.prefetch x.len token.platform false else ok ()
      else ok ()
      hash_serial_on x key f token.platform) := by
  have threshold : x.len ≥ 16384#usize ↔ 16384 ≤ x.val.length := by
    rw [ge_iff_le,UScalar.le_equiv,lit]; rfl
  simp only [hash_serial_from,HashRoute.start,bind_ok,threshold,
    bounds,Std.lift,test,decide_eq_true_eq,platform.Sme2Turn.impl.platform,prefetch_cold,
    show x.len.val = x.val.length by simp]

theorem from_platform (law : Lower host pending hot) (p : platform.Platform) (x : Input) (key : CV) (f : U8)
    (cold : Bool) (hint : cold = true → Prefetch host) :
    ∃ v, hash_serial_from p x key f cold = ok v ∧ v.val.map byte =
      (Blake3.blake3 (words key) f.val.toUInt32 (bytes x.val) 32).data.toList := by
  obtain ⟨turn,taken⟩ := law.turns p (decide (16384 ≤ x.val.length))
  obtain ⟨v,run,value⟩ := Backend.serial law.ordinary x key f turn.platform (fun _ => law.scalar)
    (law.batches ⟨key,f,turn.platform⟩ _)
  refine ⟨v,?_,value⟩
  rw [route,taken,bind_ok]
  by_cases coldCall : cold = true
  · by_cases inRange : 1025 ≤ x.val.length ∧ x.val.length < 65536
    · simp [coldCall,inRange,hint coldCall x.len turn.platform inRange,run]
    · simp [coldCall,inRange,run]
  · simp [coldCall,run]

omit host pending in
/-- No reply from either atomic service needed for a small request. -/
theorem local_turn (p : platform.Platform) :
    platform.Sme2Turn.take p false = ok ⟨p,false⟩ := by
  simp only [platform.Sme2Turn.take, Bool.false_eq_true, ↓reduceIte]

/-- Neither a turn, prefetch, parent nor batch law for either entrance. -/
theorem short (ready : Ready host) (native : ChunkKernel.Calls hot false)
    (x : Input) (key : CV) (f : U8) (small : x.val.length ≤ 1024) :
    ∃ v, hash_serial_cold x key f = ok v ∧ hash_serial x key f = ok v ∧ v.val.map byte =
      (Blake3.blake3 (words key) f.val.toUInt32 (bytes x.val) 32).data.toList := by
  obtain ⟨p,hp⟩ := ready
  have fit : x.len ≤ CHUNK_LEN := by simp [UScalar.le_equiv,CHUNK_LEN,small]
  have tiny : ¬16384 ≤ x.val.length := by omega
  have no : ¬1025 ≤ x.val.length := by omega
  let k : Backend.K := ⟨key,f,p⟩
  have run := Backend.chunk native k x small
  refine ⟨_,?_,?_,HashAll.shortOutput (Backend.domain k) x small⟩
  all_goals simp only [hash_serial_cold,hash_serial,platform.Platform.detect,hp,bind_ok,
    route,tiny,decide_false,local_turn,no,false_and,↓reduceIte,Bool.false_eq_true,
    hash_serial_on,tree.hash,fit,run,k]

end Serial
