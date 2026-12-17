import Bytes
import Checked

/-! The low byte of DETECTED is either empty or a published repr(u8)
    platform. The high byte is independent of that choice. `Platform::from_code`
    maps the family's valid tags safely without `transmute`. No inter-thread visibility claim. -/
open Aeneas Aeneas.Std Result actual_api Checked OneBlock
namespace Launch
abbrev Platform := platform.Platform

/-- Each family lists its own `repr(u8)` discriminants in its `Api/FunsExternal.lean`. -/
abbrev tag : Platform → U8 := platform.Platform.tag

theorem tags (p : Platform) :
    UScalar.cast .U8 (read_discriminant p) = tag p ∧ tag p ≠ 0#u8 ∧
    platform.Platform.from_code (tag p) = ok (some p) := by
  cases p <;> exact ⟨by rfl',by decide,by unfold platform.Platform.from_code; rfl⟩

def slot (hi lo : U8) : U16 := word (256*hi.val + lo.val)

private theorem number (hi lo : U8) : (slot hi lo).val = 256*hi.val + lo.val := by
  have a : hi.val < 256 := hi.hBounds
  have b : lo.val < 256 := lo.hBounds
  exact wval (show 256*hi.val + lo.val < 65536 by omega)

theorem low (hi lo : U8) : UScalar.cast .U8 (slot hi lo) = lo := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq,number]
  change (256*hi.val + lo.val) % 256 = lo.val
  rw [Nat.mul_add_mod_self_left]; exact Nat.mod_eq_of_lt lo.hBounds

private theorem high (hi lo : U8) : (slot hi lo &&& 65280#u16).val = 256*hi.val := by
  rw [UScalar.val_and,number,lit]
  have a : hi.val < 256 := hi.hBounds
  have b : lo.val < 256 := lo.hBounds
  let n := 256*hi.val + lo.val
  have upper : (n &&& 65280) / 2^8 = hi.val := by
    rw [Nat.and_div_two_pow]
    change (n / 256 &&& (2^8-1)) = hi.val
    rw [Nat.and_two_pow_sub_one_eq_mod]; unfold n; omega
  have lower : (n &&& 65280) % 2^8 = 0 := by rw [Nat.and_mod_two_pow]; exact Nat.and_zero _
  change n &&& 65280 = 256*hi.val
  omega

/-- Replacing the low byte preserves all eight other bits, even on retry. -/
theorem replace (hi old new : U8) :
    platform.with_platform (slot hi old) new = ok (slot hi new) := by
  let x := slot hi old &&& 65280#u16
  let y := UScalar.cast .U16 new
  have a : x.val = 256*hi.val := high hi old
  have b : y.val = new.val := by
    unfold y; rw [UScalar.cast_val_eq]
    have : new.val < 256 := new.hBounds
    exact Nat.mod_eq_of_lt (show new.val < 65536 by omega)
  have v : x.val + y.val = (slot hi new).val := by rw [a,b,number]
  have fit : x.val + y.val ≤ UScalar.max .U16 := by
    rw [v,UScalar.max]; have := (slot hi new).hBounds; omega
  obtain ⟨z,run,hz⟩ := succeeds (UScalar.add_spec (x := x) (y := y) fit)
  have sum : x + y = ok (slot hi new) := run.trans (congrArg ok (UScalar.eq_of_val_eq (hz.trans v)))
  have wrap : U16.wrapping_add x y = slot hi new := by
    apply UScalar.eq_of_val_eq
    rw [U16.wrapping_add_val_eq,v,UScalar.size,Nat.mod_eq_of_lt (slot hi new).hBounds]
  have both := And.intro sum wrap
  unfold x y at both
  simp only [platform.with_platform,Std.lift,bind_ok,both]

theorem initial : platform.DETECTED = ok ⟨0#u16⟩ ∧ self_test.INIT_STATE = ok ⟨0#u64⟩ := by
  rw [platform.DETECTED,self_test.INIT_STATE]; exact ⟨rfl,rfl⟩

theorem inspected (h : Runtime) (hi lo : U8)
    (read : h.startup.read ⟨0#u16⟩ .Acquire = ok (slot hi lo)) :
    @platform.is_initialized h = ok (lo != 0#u8) := by
  simp only [platform.is_initialized,initial,core.sync.atomic.AtomicU16Align2U16.load,
    bind_ok,read,platform.is_initialized_word,Std.lift,low]

theorem published (h : Runtime) (hi : U8) (p : Platform)
    (read : h.startup.read ⟨0#u16⟩ .Relaxed = ok (slot hi (tag p))) :
    @platform.Platform.detect h = ok p := by
  simp only [platform.Platform.detect,initial,core.sync.atomic.AtomicU16Align2U16.load,
    bind_ok,read,Std.lift,low,(tags p).2.2]

theorem premature (h : Runtime) (hi : U8)
    (read : h.startup.read ⟨0#u16⟩ .Relaxed = ok (slot hi 0#u8)) :
    @platform.Platform.detect h = fail .panic := by
  have none0 : platform.Platform.from_code 0#u8 = ok none := by
    unfold platform.Platform.from_code; rfl
  simp only [platform.Platform.detect,initial,core.sync.atomic.AtomicU16Align2U16.load,
    bind_ok,read,Std.lift,low,none0,platform.not_initialized]

/-- Subsequent reads see the given word. Even the initialization service
    calls would fail on this path. -/
abbrev warm (v : U16) : Startup where
  read _ _ := ok v
  pid := fail .panic
  enter _ _ _ _ _ := fail .panic
  finish _ _ _ := fail .panic
  record _ _ _ _ _ := fail .panic
  checks := fail .panic
  wait _ := fail .panic

end Launch
