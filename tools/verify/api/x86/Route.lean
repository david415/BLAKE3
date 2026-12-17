import Backend

/-! On x86-64 the turn operation retains the selected platform regardless
    of length. The hot and cold entrances share the entire tree walk. -/
open Aeneas Aeneas.Std Result actual_api actual_api.throughput OneBlock Walk Checked

namespace HashAll

structure Inputs (h : Runtime) (b : Pending) (r : RootCalls) : Prop where
  ready : Ready h
  ordinary : C1 h
  rows : ∀ k stop, @Backend.OpenRows b r k stop

variable [host : Runtime] [pending : Pending] [hot : RootCalls]

/-- Even on a pinned receiver there is no separate accelerator or prefetch
    law. No success hypothesis for the worker on the right. -/
theorem route (s : TreeHasher) (x : Input) (p : platform.Platform) (detected : platform.Platform.detect = ok p) :
    s.hash x = hash_serial_on x s.domain.key s.domain.flags p := by
  simp only [TreeHasher.hash,TreeHasher.turn,HashRoute.start,bind_ok,TreeHasher.turn_if,
    selected s p detected,platform.Sme2Turn.take,platform.Sme2Turn.impl.platform,
    domain.Domain.impl.key,domain.Domain.impl.flags]

theorem hash (laws : Inputs host pending hot) (s : TreeHasher) (x : Input) :
    ∃ out, s.hash x = ok out ∧ out.val.map byte =
      (Blake3.blake3 (words s.domain.key) s.domain.flags.val.toUInt32 (bytes x.val) 32).data.toList := by
  obtain ⟨p,detected⟩ := laws.ready
  rw [route s x p detected]
  exact Backend.serial laws.ordinary x _ _ p (laws.rows _ _)

end HashAll

namespace Serial

abbrev Lower := HashAll.Inputs
/-- No prefetch service in this translation. -/
def Prefetch (_ : Runtime) : Prop := True

theorem realized (p : platform.Platform) :
    ∃ h b r, @platform.Platform.detect h = ok p ∧ Lower h b r ∧ Prefetch h ∧ HashAll.Inputs h b r := by
  obtain ⟨h,b,r,det,native,rows⟩ := Backend.witness p
  have laws : Lower h b r := ⟨⟨p,det⟩,native,rows⟩
  exact ⟨h,b,r,det,laws,trivial,laws⟩

variable [host : Runtime] [pending : Pending] [hot : RootCalls]

theorem route (p : platform.Platform) (x : Input) (key : CV) (f : U8) (cold : Bool) :
    hash_serial_from p x key f cold = hash_serial_on x key f p := by
  simp only [hash_serial_from,HashRoute.start,bind_ok,platform.Sme2Turn.take,platform.Sme2Turn.impl.platform]

theorem from_platform (law : Lower host pending hot) (p : platform.Platform) (x : Input) (key : CV) (f : U8)
    (cold : Bool) (_ : cold = true → Prefetch host) :
    ∃ v, hash_serial_from p x key f cold = ok v ∧ v.val.map byte =
      (Blake3.blake3 (words key) f.val.toUInt32 (bytes x.val) 32).data.toList := by
  rw [route]
  exact Backend.serial law.ordinary x key f p (law.rows _ _)

end Serial
