import Murphi.Semantics.Domain

open Murphi

/-
  var x : 0..9;
      r : record a : 0..9; b : array [0..1] of boolean; end;

with x = 5, r.a = 1, r.b[0] = false, r.b[1] = true.
-/
def store : Store := #[
  .int 5,
  .record [("a", .int 1), ("b", .array [(.int 0, .bool false), (.int 1, .bool true)])]
]

-- Empty path: the whole variable.
example : store.read { slot := 0 } = .ok (.int 5) := rfl

-- Path of length 1, with a field selector: `r.a`.
example : store.read { slot := 1, path := [.field "a"] } = .ok (.int 1) := rfl

-- Path of length 2, a field selector and then an index (value) selector: `r.b[1]`.
example : store.read { slot := 1, path := [.field "b", .index (.int 1)] } = .ok (.bool true) := rfl

-- Writing `r.b[0] := true` changes only that element.
example : (store.write { slot := 1, path := [.field "b", .index (.int 0)] } (.bool true)) =
    .ok #[.int 5, .record [("a", .int 1), ("b", .array [(.int 0, .bool true), (.int 1, .bool true)])]] :=
  rfl
