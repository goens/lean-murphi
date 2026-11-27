import Murphi.Syntax.AST
import Murphi.ToBatteries

/-!
# Semantic domains for Murphi

This file defines the domains that Murphi syntax is interpreted into:

* `Value`: runtime values. A single universal value type is used (instead of
  interpreting each Murphi type as a separate Lean type) because the AST is
  untyped and refers to types by name. The connection to typed Lean values is
  made separately, through `Ty`.
* `Ty`: resolved Murphi types. Each type denotes a finite set of values
  (`Ty.check`), and simple types can be enumerated (`Ty.values`).
* `Store`: the memory. Every variable (global or local) lives in a numbered
  slot; globals occupy the first slots, and locals are pushed on top and popped
  when their scope ends. Referring to variables by slot rather than by name
  means aliases and `var` parameters keep pointing at the right variable even
  when an inner scope shadows its name.
-/

namespace Murphi

/-! ## Definitions -/

/-- Runtime values. Records and arrays are self-describing association lists:
records are keyed by field name, arrays by index value (in index-type order).
`undef` is Murphi's undefined value. It only appears at scalar positions: an
undefined record is a record of undefined fields. -/
inductive Value
  | undef
  | bool : Bool → Value
  | int : Int → Value
  | enum : ID → Value
  /-- A value of a scalarset, `0` up to its bound (exclusive), as in rumur. -/
  | scalar : Nat → Value
  | record : List (ID × Value) → Value
  | array : List (Value × Value) → Value
  deriving Repr, Inhabited

/-- Resolved Murphi types. `boolean` is kept apart from enumerations so that it
corresponds directly to Lean's `Bool`. -/
inductive Ty
  | bool
  | range : Int → Int → Ty
  | enum : List ID → Ty
  /-- A scalarset with a given bound. Its values can only be compared with `=`
  and `!=`; like enumeration constants, they do not carry their type. -/
  | scalarset : Nat → Ty
  | record : List (ID × Ty) → Ty
  | array : Ty → Ty → Ty
  deriving Repr, Inhabited

/-- Errors in the model, which Murphi reports when the verifier reaches them. -/
inductive RuntimeErr
  /-- A failed `assert`, with its message. -/
  | assertion : String → RuntimeErr
  /-- An `error` statement, with its message. -/
  | error : String → RuntimeErr
  /-- A value outside the range of the type it is stored as: value, lower and
  upper bound. -/
  | outOfRange : Int → Int → Int → RuntimeErr
  | indexOutOfRange
  | undefinedRead
  /-- An arithmetic result that does not fit the value type, with the operation
  (`addition`, `negation`, ...). -/
  | overflow : String → RuntimeErr
  | divisionByZero
  | modulusByZero
  | forStepZero
  /-- A `for` loop whose step goes away from its upper bound. -/
  | forStepWrongDirection
  /-- A function ended without a `return`. -/
  | missingReturn
  deriving Repr, DecidableEq, Inhabited

/-- Ways in which evaluation can fail. -/
inductive Err
  /-- An error in the model, which Murphi reports at runtime. -/
  | runtime : RuntimeErr → Err
  /-- The program is ill-formed (unbound name, type mismatch, ...) or uses a
  construct outside the supported fragment. Murphi would reject such a program
  at compile time; for well-formed programs this never happens. -/
  | static : String → Err
  /-- A bound of the approximation was exhausted: call depth or `while` loop
  iterations (see `Config`). This is not an error of the model, only of the
  chosen approximation. -/
  | outOfFuel
  /-- An `assume` statement failed. This is not an error either: the enclosing
  rule, guard or startstate has no result, and checking goes on. -/
  | assumption
  deriving Repr, DecidableEq, Inhabited

/-- One step into a compound value. -/
inductive Selector
  | field : ID → Selector
  | index : Value → Selector
  deriving Repr, Inhabited

/-- A location in the store: a slot and a path into the value stored there.
The slot is the variable's position in the store: globals come first, in
declaration order, followed by the locals of the currently active scopes
(rules, procedures), innermost last. -/
structure Loc where
  slot : Nat
  path : List Selector := []
  deriving Repr, Inhabited

abbrev Store := Array Value

/-! ## Values -/

mutual

def Value.decEq (a b : Value) : Decidable (a = b) :=
  match Nat.decEq a.ctorIdx b.ctorIdx with
  | isTrue h =>
    match a, b, h with
    | .undef, .undef, _ => isTrue rfl
    | .bool x, .bool y, _ => decidable_of_iff (x = y) (by simp)
    | .int x, .int y, _ => decidable_of_iff (x = y) (by simp)
    | .enum x, .enum y, _ => decidable_of_iff (x = y) (by simp)
    | .scalar x, .scalar y, _ => decidable_of_iff (x = y) (by simp)
    | .record fs, .record gs, _ =>
      have := Value.decEqFields fs gs
      decidable_of_iff (fs = gs) (by simp)
    | .array es, .array fs, _ =>
      have := Value.decEqElems es fs
      decidable_of_iff (es = fs) (by simp)
  | isFalse h => isFalse fun e => h (e ▸ rfl)
termination_by structural a

def Value.decEqFields (as bs : List (ID × Value)) : Decidable (as = bs) :=
  match as, bs with
  | [], [] => isTrue rfl
  | (f, v) :: as, (g, w) :: bs =>
    have := Value.decEq v w; have := Value.decEqFields as bs
    decidable_of_iff ((f = g ∧ v = w) ∧ as = bs) (by simp)
  | [], _ :: _ | _ :: _, [] => isFalse (by simp)
termination_by structural as

def Value.decEqElems (as bs : List (Value × Value)) : Decidable (as = bs) :=
  match as, bs with
  | [], [] => isTrue rfl
  | (i, v) :: as, (j, w) :: bs =>
    have := Value.decEq i j; have := Value.decEq v w; have := Value.decEqElems as bs
    decidable_of_iff ((i = j ∧ v = w) ∧ as = bs) (by simp)
  | [], _ :: _ | _ :: _, [] => isFalse (by simp)
termination_by structural as

end

instance : DecidableEq Value := Value.decEq

def Value.isUndef : Value → Bool
  | .undef => true
  | _ => false

def Value.isScalar : Value → Bool
  | .bool _ | .int _ | .enum _ | .scalar _ => true
  | _ => false

/-- Reading an undefined scalar is an error, as in rumur. Compound values may
still contain undefined parts. -/
def Value.readDefined (v : Value) : Except Err Value :=
  if v.isUndef then throw (.runtime .undefinedRead) else pure v

def Value.asBool : Value → Except Err Bool
  | .bool b => pure b
  | v => throw (.static s!"expected a boolean, got {repr v}")

def Value.asInt : Value → Except Err Int
  | .int n => pure n
  | v => throw (.static s!"expected an integer, got {repr v}")

def lookupField (fs : List (ID × Value)) (f : ID) : Except Err Value :=
  match fs.lookup f with
  | some v => pure v
  | none => throw (.static s!"no field {f}")

/-- Array indices of variables are checked against the index type before a
location is built, so a missing index only arises for read-only values. -/
def lookupElem (es : List (Value × Value)) (i : Value) : Except Err Value :=
  match es.lookup i with
  | some v => pure v
  | none => throw (.runtime .indexOutOfRange)

/-- The part of a value at a path. -/
def Value.get : Value → List Selector → Except Err Value
  | v, [] => pure v
  | .record fs, .field f :: p => do (← lookupField fs f).get p
  | .array es, .index i :: p => do (← lookupElem es i).get p
  | v, s :: _ => throw (.static s!"selector {repr s} does not apply to {repr v}")

/-- Replace the part of a value at a path, leaving everything else unchanged. -/
def Value.set : Value → List Selector → Value → Except Err Value
  | _, [], w => pure w
  | .record fs, .field f :: p, w => do
    return .record (fs.replaceLookup f (← (← lookupField fs f).set p w))
  | .array es, .index i :: p, w => do
    return .array (es.replaceLookup i (← (← lookupElem es i).set p w))
  | v, s :: _, _ => throw (.static s!"selector {repr s} does not apply to {repr v}")

/-! ## Murphi types -/

mutual

def Ty.decEq (a b : Ty) : Decidable (a = b) :=
  match Nat.decEq a.ctorIdx b.ctorIdx with
  | isTrue h =>
    match a, b, h with
    | .bool, .bool, _ => isTrue rfl
    | .range lo hi, .range lo' hi', _ => decidable_of_iff (lo = lo' ∧ hi = hi') (by simp)
    | .enum cs, .enum cs', _ => decidable_of_iff (cs = cs') (by simp)
    | .scalarset n, .scalarset n', _ => decidable_of_iff (n = n') (by simp)
    | .record fs, .record gs, _ =>
      have := Ty.decEqFields fs gs
      decidable_of_iff (fs = gs) (by simp)
    | .array i e, .array i' e', _ =>
      have := Ty.decEq i i'; have := Ty.decEq e e'
      decidable_of_iff (i = i' ∧ e = e') (by simp)
  | isFalse h => isFalse fun e => h (e ▸ rfl)
termination_by structural a

def Ty.decEqFields (as bs : List (ID × Ty)) : Decidable (as = bs) :=
  match as, bs with
  | [], [] => isTrue rfl
  | (f, s) :: as, (g, t) :: bs =>
    have := Ty.decEq s t; have := Ty.decEqFields as bs
    decidable_of_iff ((f = g ∧ s = t) ∧ as = bs) (by simp)
  | [], _ :: _ | _ :: _, [] => isFalse (by simp)
termination_by structural as

end

instance : DecidableEq Ty := Ty.decEq

/-- The values of a simple type, in order. `none` for records and arrays,
which cannot be enumerated over (used as array indices or quantified over). -/
def Ty.values : Ty → Option (List Value)
  | .bool => some [.bool false, .bool true]
  | .range lo hi => some <| (List.range (hi - lo + 1).toNat).map fun (k : Nat) => .int (lo + k)
  | .enum cs => some <| cs.map .enum
  | .scalarset n => some <| (List.range n).map .scalar
  | _ => none

def Ty.isSimple : Ty → Bool
  | .bool | .range _ _ | .enum _ | .scalarset _ => true
  | .record _ | .array _ _ => false

mutual
/-- Build a value of a type by choosing a value for every scalar position. -/
def Ty.build (leaf : Ty → Value) : Ty → Value
  | .record fs => .record (Ty.buildFields leaf fs)
  | .array i e => .array <| (i.values.getD []).map fun k => (k, e.build leaf)
  | t => leaf t

def Ty.buildFields (leaf : Ty → Value) : List (ID × Ty) → List (ID × Value)
  | [] => []
  | (f, t) :: fs => (f, t.build leaf) :: Ty.buildFields leaf fs
end

/-- The completely undefined value of a type: what variables start as. -/
def Ty.undefValue : Ty → Value := Ty.build fun _ => .undef

/-- The value `clear` sets a variable to: every scalar is set to the first value
of its type, as in rumur. -/
def Ty.clearValue : Ty → Value := Ty.build fun t => (t.values.bind (·.head?)).getD .undef

mutual
/-- All enumeration constants mentioned in a type. Declaring a variable or type
with an (anonymous) enumeration brings its constants into scope. -/
def Ty.enumConsts : Ty → List ID
  | .enum cs => cs
  | .record fs => Ty.enumConstsFields fs
  | .array i e => i.enumConsts ++ e.enumConsts
  | _ => []

def Ty.enumConstsFields : List (ID × Ty) → List ID
  | [] => []
  | (_, t) :: fs => t.enumConsts ++ Ty.enumConstsFields fs
end

mutual
/-- Check that a value belongs to a type. Values outside an integer range are a
runtime error (this is how Murphi reports out-of-range assignments); values of the
wrong shape are a static error. Undefined scalars belong to every scalar type. -/
def Ty.check : Ty → Value → Except Err Unit
  | .bool, .undef | .range _ _, .undef | .enum _, .undef | .scalarset _, .undef => pure ()
  | .bool, .bool _ => pure ()
  | .range lo hi, .int n =>
    if lo ≤ n ∧ n ≤ hi then pure ()
    else throw (.runtime (.outOfRange n lo hi))
  | .enum cs, .enum c =>
    if cs.contains c then pure () else throw (.static s!"{c} is not a constant of enum {cs}")
  | .scalarset n, .scalar i =>
    if i < n then pure () else throw (.static s!"{i} is not a value of scalarset({n})")
  | .record fts, .record fvs => Ty.checkFields fts fvs
  | .array i e, .array es =>
    if (i.values.getD []) == es.map (·.1) then Ty.checkElems e es
    else throw (.static "array value does not match its index type")
  | t, v => throw (.static s!"value {repr v} does not have type {repr t}")

def Ty.checkFields : List (ID × Ty) → List (ID × Value) → Except Err Unit
  | [], [] => pure ()
  | (f, t) :: fts, (g, v) :: fvs =>
    if f == g then do t.check v; Ty.checkFields fts fvs
    else throw (.static s!"record field mismatch: expected {f}, got {g}")
  | _, _ => throw (.static "record value does not match its type")

def Ty.checkElems (e : Ty) : List (Value × Value) → Except Err Unit
  | [] => pure ()
  | (_, v) :: es => do e.check v; Ty.checkElems e es
end

/-! ## Errors -/

def RuntimeErr.toString : RuntimeErr → String
  | .assertion msg => s!"assertion failed: {msg}"
  | .error msg => msg
  | .outOfRange n lo hi => s!"value {n} out of range {lo}..{hi}"
  | .indexOutOfRange => "index out of range"
  | .undefinedRead => "read of undefined value"
  | .overflow op => s!"integer overflow in {op}"
  | .divisionByZero => "division by zero"
  | .modulusByZero => "modulus by zero"
  | .forStepZero => "for loop with step 0"
  | .forStepWrongDirection => "for loop with a step going away from its upper bound"
  | .missingReturn => "function ended without returning a value"

def Err.toString : Err → String
  | .runtime e => s!"runtime error: {e.toString}"
  | .static msg => s!"static error: {msg}"
  | .outOfFuel => "out of fuel (call depth or loop iterations exceeded)"
  | .assumption => "assumption failed"

instance : ToString Err := ⟨Err.toString⟩

/-! ## Locations -/

deriving instance DecidableEq for Selector, Loc

def Loc.appendField (l : Loc) (f : ID) : Loc := { l with path := l.path ++ [.field f] }
def Loc.appendIndex (l : Loc) (i : Value) : Loc := { l with path := l.path ++ [.index i] }

/-! ## Store -/

def Store.slot (s : Store) (n : Nat) : Except Err Value :=
  match s[n]? with
  | some v => pure v
  | none => throw (.static s!"invalid slot {n}")

def Store.read (s : Store) (l : Loc) : Except Err Value := do
  (← s.slot l.slot).get l.path

def Store.write (s : Store) (l : Loc) (w : Value) : Except Err Store := do
  return s.set! l.slot (← (← s.slot l.slot).set l.path w)

end Murphi
