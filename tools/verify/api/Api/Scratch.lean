module
public import Api.Block
@[expose] public section
open Aeneas Aeneas.Std Result
namespace actual_api

/-- The context's UTF-8 bytes, without Unicode normalization. The Aeneas
    `Str` type already carries the byte slice. -/
def core.str.Str.as_bytes (s : Str) : Result (Slice U8) := ok s

def core.mem.maybe_uninit.MaybeUninit.uninit (T : Type u) : Result (Option T) := ok none

/-- A write supplies the new value together with the mutable loan's writeback.
    No read of uninitialized storage or assumption about native stack contents. -/
def core.mem.maybe_uninit.MaybeUninit.write {T : Type u} (_ : Option T) (x : T) :
    Result (T × (T → Option T)) := ok (x, some)

end actual_api
