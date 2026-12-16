module
public import Api.Block
@[expose] public section
open Aeneas Aeneas.Std Result
namespace actual_api

/-- The context's UTF-8 bytes, without Unicode normalization. The Aeneas
    `Str` type already carries the byte slice. -/
def core.str.Str.as_bytes (s : Str) : Result (Slice U8) := ok s

/-- Only construction and writing are used. A write supplies the new value
    together with the mutable loan's writeback. There is no read of uninitialized
    storage or assumption about a block's address or native stack contents. -/
abbrev core.mem.maybe_uninit.MaybeUninit (T : Type u) := Option T

def core.mem.maybe_uninit.MaybeUninit.uninit (T : Type u) : Result (Option T) := ok none

def core.mem.maybe_uninit.MaybeUninit.write {T : Type u} (_ : Option T) (x : T) :
    Result (T × (T → Option T)) := ok (x, some)

end actual_api
