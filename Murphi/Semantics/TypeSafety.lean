import Murphi.Semantics.WellFormed

/-!
# Type safety of expressions

The typing of the well-formedness check is sound for expressions without
quantifiers: evaluating a well-typed expression raises no `static` error, and
its value has the type the check computed. Calls are assumed to behave
(`FunOk`): that functions do is a property of statements.
-/

namespace Murphi

namespace WellFormed

mutual
/-- Values of a type, up to range checks (runtime errors). Scalars may be
undefined, as in `Ty.undefValue`. -/
inductive HasType : Ty → Value → Prop
  | undef : t.isSimple → HasType t .undef
  | bool : HasType .bool (.bool b)
  | int : HasType (.range lo hi) (.int n)
  | enum : c ∈ cs → HasType (.enum cs) (.enum c)
  | scalar : i < n → HasType (.scalarset n) (.scalar i)
  | record : HasTypeFields fts fvs → HasType (.record fts) (.record fvs)
  | array (indices : idx.values.getD [] = es.map (·.1)) (elems : ∀ p ∈ es, HasType elem p.2) :
      HasType (.array idx elem) (.array es)

inductive HasTypeFields : List (ID × Ty) → List (ID × Value) → Prop
  | nil : HasTypeFields [] []
  | cons : HasType t v → HasTypeFields fts fvs → HasTypeFields ((f, t) :: fts) ((f, v) :: fvs)
end

inductive HasSType : STy → Value → Prop
  | int : HasSType .int (.int n)
  | ty : HasType t v → HasSType (.ty t) v

/-- What expressions evaluate to: `readDefined` rules out undefined scalars. -/
structure HasDefinedSType (t : STy) (v : Value) : Prop where
  hasType : HasSType t v
  defined : v ≠ .undef

/-- A result that satisfies `P`, or an error that is not static. -/
inductive Sound {α : Type} (P : α → Prop) : Except Err α → Prop
  | ok : P a → Sound P (.ok a)
  | nonStatic : (∀ msg, err ≠ .static msg) → Sound P (.error err)

abbrev SoundResult (t : STy) : Except Err Value → Prop := Sound (HasDefinedSType t)

inductive CallOk (ret : Ty) : Except Err (Option Value × List String) → Prop
  | returns : HasDefinedSType (.ty ret) v → CallOk ret (.ok (some v, covers))
  | nonStatic : (∀ msg, err ≠ .static msg) → CallOk ret (.error err)

inductive HasParamTypes : List (Bool × Ty) → List Value → Prop
  | nil : HasParamTypes [] []
  | cons : HasDefinedSType (.ty t) v → HasParamTypes ps vs →
      HasParamTypes ((isVar, t) :: ps) (v :: vs)

/-- On arguments of its parameter types, a function returns a value of its
result type or fails without a static error. -/
def FunOk (s : Store) (p : ProcSem) (params : List (Bool × Ty)) (ret : Ty) : Prop :=
  ∀ vs, HasParamTypes params vs → CallOk ret ((p.call (vs.map .val)).run' s)

inductive SymOk (ctx : Ctx) (s : Store) (x : ID) : Sym → Prop
  | const : ctx.lookup x = .ok (.val v) → HasSType t v → SymOk ctx s x (.const c t)
  | loop : ctx.lookup x = .ok (.val v) → HasSType t v → SymOk ctx s x (.loop t)
  | val : ctx.lookup x = .ok (.val v) → HasSType t v → SymOk ctx s x (.val t)
  | var : ctx.lookup x = .ok (.var n t) → s.slot n = .ok v → HasType t v →
      SymOk ctx s x (.var (.ty t))
  | alias : ctx.lookup x = .ok (.alias l t) → s.read l = .ok v → HasType t v →
      SymOk ctx s x (.var (.ty t))
  | function : ctx.lookupProc? x = some p → FunOk s p ps ret → SymOk ctx s x (.proc ps (some ret))
  | procedure : SymOk ctx s x (.proc ps none)
  | type : SymOk ctx s x (.type t)

structure Agrees (cfg : Config) (sc : Scope) (ctx : Ctx) (s : Store) : Prop where
  cfg : ctx.cfg = cfg
  syms : ∀ x sym, sc.lookup x = some sym → SymOk ctx s x sym
  isundefinedNotDeclared : ctx.lookupProc? "isundefined" = none

end WellFormed

mutual
def Expr.QuantifierFree : Expr → Prop
  | .designator d => d.QuantifierFree
  | .integerConst _ => True
  | .call _ args => Expr.QuantifierFreeList args
  | .universal .. | .existential .. => False
  | .binop _ a b => a.QuantifierFree ∧ b.QuantifierFree
  | .negation a | .unaryMinus a => a.QuantifierFree
  | .conditional c a b => c.QuantifierFree ∧ a.QuantifierFree ∧ b.QuantifierFree

def Expr.QuantifierFreeList : List Expr → Prop
  | [] => True
  | e :: es => e.QuantifierFree ∧ Expr.QuantifierFreeList es

def Designator.QuantifierFree : Designator → Prop
  | .mk _ sels => Designator.QuantifierFreeSels sels

def Designator.QuantifierFreeSels : List (ID ⊕ Expr) → Prop
  | [] => True
  | .inl _ :: sels => Designator.QuantifierFreeSels sels
  | .inr e :: sels => e.QuantifierFree ∧ Designator.QuantifierFreeSels sels
end

namespace WellFormed

/-! ## Sound results -/

theorem Sound.bind {P : α → Prop} {Q : β → Prop} {x : Except Err α} {f : α → Except Err β}
    (hx : Sound P x) (hf : ∀ a, P a → Sound Q (f a)) : Sound Q (x >>= f) := by
  cases hx with
  | ok h => exact hf _ h
  | nonStatic h => exact .nonStatic h

theorem Sound.mono {P Q : α → Prop} {x : Except Err α} (hx : Sound P x)
    (h : ∀ a, P a → Q a) : Sound Q x := by
  cases hx with
  | ok ha => exact .ok (h _ ha)
  | nonStatic h => exact .nonStatic h

/-! ## Successful runs of the check -/

section
variable {α β : Type} {cfg : Config} {sc sc' sc'' : Scope}

theorem run_bind_ok {x : CheckM α} {f : α → CheckM β} {b : β} :
    ((x >>= f).run sc).run cfg = .ok (b, sc'') ↔
      ∃ a sc', (x.run sc).run cfg = .ok (a, sc') ∧ ((f a).run sc').run cfg = .ok (b, sc'') := by
  simp [StateT.run_bind, ReaderT.run_bind, Except.bind_eq_ok]

theorem run_pure_ok {a b : α} :
    ((Pure.pure a : CheckM α).run sc).run cfg = .ok (b, sc') ↔ a = b ∧ sc = sc' := by
  simp [StateT.run_pure, ReaderT.run_pure, Except.pure_eq_ok]

theorem run_throw_ok {msg : String} {b : α} :
    ((MonadExcept.throw msg : CheckM α).run sc).run cfg ≠ .ok (b, sc') :=
  fun h => nomatch h

theorem run_lookupSym_ok {x : ID} {o : Option Sym} :
    ((lookupSym x).run sc).run cfg = .ok (o, sc') ↔ o = sc.lookup x ∧ sc = sc' := by
  change Except.ok (sc.lookup x, sc) = _ ↔ _
  simp [eq_comm]

theorem run_read_bind {f : Config → CheckM β} :
    ((read >>= f).run sc).run cfg = ((f cfg).run sc).run cfg := rfl

theorem run_lookupSym_bind {x : ID} {f : Option Sym → CheckM β} :
    ((lookupSym x >>= f).run sc).run cfg = ((f (sc.lookup x)).run sc).run cfg := rfl

theorem run_expect_bind_ok {b : Bool} {msg : String} {f : Unit → CheckM β} {p : β × Scope} :
    ((expect b msg >>= f).run sc).run cfg = .ok p ↔ b = true ∧ ((f ()).run sc).run cfg = .ok p := by
  cases b
  · exact ⟨(nomatch ·), fun ⟨h, _⟩ => nomatch h⟩
  · exact ⟨fun h => ⟨rfl, h⟩, fun ⟨_, h⟩ => h⟩

theorem run_throw_bind_ok {msg : String} {f : α → CheckM β} {p : β × Scope} :
    ((MonadExcept.throw msg >>= f).run sc).run cfg ≠ .ok p :=
  fun h => nomatch h

end

/-! ## Values of a type -/

section
variable {t a b : STy} {v w : Value}

theorem STy.isInt_cases (h : t.isInt) : t = .int ∨ ∃ lo hi, t = .ty (.range lo hi) := by
  rcases t with _ | (_ | _ | _ | _ | _ | _) <;> simp_all [STy.isInt]

theorem HasDefinedSType.ofInt {n : Int} : HasDefinedSType .int (.int n) := ⟨.int, by simp⟩

theorem HasDefinedSType.ofBool {b : Bool} : HasDefinedSType (.ty .bool) (.bool b) :=
  ⟨.ty .bool, by simp⟩

theorem HasDefinedSType.asBool (h : HasDefinedSType (.ty .bool) v) : ∃ b, v = .bool b := by
  obtain ⟨h, hd⟩ := h
  cases h with
  | ty h =>
    cases h with
    | undef => exact absurd rfl hd
    | bool => exact ⟨_, rfl⟩

theorem HasDefinedSType.asInt (h : HasDefinedSType t v) (ht : t.isInt) : ∃ n, v = .int n := by
  obtain ⟨h, hd⟩ := h
  rcases STy.isInt_cases ht with rfl | ⟨lo, hi, rfl⟩
  · cases h; exact ⟨_, rfl⟩
  · cases h with
    | ty h =>
      cases h with
      | undef => exact absurd rfl hd
      | int => exact ⟨_, rfl⟩

theorem HasDefinedSType.isScalar (h : HasDefinedSType t v) (ht : t.isSimple) : v.isScalar := by
  obtain ⟨h, hd⟩ := h
  cases h with
  | int => rfl
  | ty h =>
    cases h <;> first | rfl | exact absurd rfl hd | simp [STy.isSimple, Ty.isSimple] at ht

/-- Integers coerce to any range; otherwise the types are the same. -/
theorem HasDefinedSType.coerce (hc : a.coerces b) (h : HasDefinedSType a v) :
    HasDefinedSType b v := by
  simp only [STy.coerces, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
  rcases hc with ⟨ha, hb⟩ | rfl
  · obtain ⟨n, rfl⟩ := h.asInt ha
    rcases STy.isInt_cases hb with rfl | ⟨lo, hi, rfl⟩
    · exact .ofInt
    · exact ⟨.ty .int, by simp⟩
  · exact h

theorem STy.coerces_comm : a.coerces b = b.coerces a := by
  unfold STy.coerces
  rw [Bool.and_comm]
  by_cases h : a = b
  · subst h; rfl
  · rw [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]

theorem readDefined_sound (h : HasSType t v) : SoundResult t v.readDefined := by
  unfold Value.readDefined
  cases v with
  | undef => exact .nonStatic (by simp)
  | _ => exact .ok ⟨h, by simp⟩

theorem HasTypeFields.lookup {fts : List (ID × Ty)} {fvs : List (ID × Value)} {f : ID} {ft : Ty} :
    HasTypeFields fts fvs → fts.lookup f = some ft → ∃ v, fvs.lookup f = some v ∧ HasType ft v
  | .nil, h => nomatch h
  | .cons (f := g) hv hs, h => by
    cases hfg : f == g
    · simp only [List.lookup, hfg] at h ⊢
      exact hs.lookup h
    · simp only [List.lookup, hfg, Option.some.injEq] at h ⊢
      exact ⟨_, rfl, h ▸ hv⟩

theorem List.mem_of_lookup {es : List (Value × Value)} {i v : Value} (h : es.lookup i = some v) :
    ∃ k, (k, v) ∈ es := by
  induction es with
  | nil => nomatch h
  | cons e es ih =>
    obtain ⟨k, w⟩ := e
    cases hik : i == k
    · simp only [List.lookup, hik] at h
      obtain ⟨k', hk'⟩ := ih h
      exact ⟨k', List.mem_cons_of_mem _ hk'⟩
    · simp only [List.lookup, hik, Option.some.injEq] at h
      exact ⟨k, h ▸ List.mem_cons_self⟩

end

/-! ## Reading values -/

theorem Value.get_append (v : Value) (p q : List Selector) :
    v.get (p ++ q) = v.get p >>= (·.get q) := by
  induction p generalizing v with
  | nil => simp [Value.get]
  | cons sel p ih =>
    cases v <;> cases sel <;> simp [Value.get, ih, bind_assoc]
    all_goals rfl

theorem Store.read_append {s : Store} {l : Loc} {sel : Selector} :
    s.read { l with path := l.path ++ [sel] } = s.read l >>= (·.get [sel]) := by
  simp [Store.read, Value.get_append, bind_assoc]

theorem lookupField_sound {fts : List (ID × Ty)} {fvs : List (ID × Value)} {f : ID} {ft : Ty}
    (hf : HasTypeFields fts fvs) (hft : fts.lookup f = some ft) :
    Sound (HasType ft) (lookupField fvs f) := by
  obtain ⟨v, hv, h⟩ := hf.lookup hft
  simp only [lookupField, hv]
  exact .ok h

theorem lookupElem_sound {es : List (Value × Value)} {i : Value} {elem : Ty}
    (h : ∀ p ∈ es, HasType elem p.2) : Sound (HasType elem) (lookupElem es i) := by
  unfold lookupElem
  split
  · rename_i v hv
    obtain ⟨k, hk⟩ := List.mem_of_lookup hv
    exact .ok (h _ hk)
  · exact .nonStatic (by simp)

/-! ## Operators and calls -/

theorem literal_sound {vt : ValueType} {n : Int} (h : vt.fits n) :
    SoundResult .int (literal vt n) := by
  simp only [literal, h, ↓reduceIte]
  exact .ok .ofInt

theorem checkOverflow_sound {vt : ValueType} {op : String} {n : Int} :
    SoundResult .int (checkOverflow vt op n) := by
  unfold checkOverflow
  split
  · exact .ok .ofInt
  · exact .nonStatic (by simp)

theorem evalBinop_arith_sound {vt : ValueType} {op : BinOp} {ta tb : STy} {v w : Value}
    (hop : op = "+" ∨ op = "-" ∨ op = "*" ∨ op = "/" ∨ op = "%")
    (ha : ta.isInt) (hb : tb.isInt) (hv : HasDefinedSType ta v) (hw : HasDefinedSType tb w) :
    SoundResult .int (evalBinop vt op v w) := by
  obtain ⟨m, rfl⟩ := hv.asInt ha
  obtain ⟨n, rfl⟩ := hw.asInt hb
  rcases hop with rfl | rfl | rfl | rfl | rfl <;>
    simp only [evalBinop, Value.asInt, pure_bind] <;>
    repeat' (first | exact checkOverflow_sound | exact .ok .ofInt | exact .nonStatic (by simp) | split)

theorem evalBinop_compare_sound {vt : ValueType} {op : BinOp} {ta tb : STy} {v w : Value}
    (hop : op = "<" ∨ op = "<=" ∨ op = ">" ∨ op = ">=")
    (ha : ta.isInt) (hb : tb.isInt) (hv : HasDefinedSType ta v) (hw : HasDefinedSType tb w) :
    SoundResult (.ty .bool) (evalBinop vt op v w) := by
  obtain ⟨m, rfl⟩ := hv.asInt ha
  obtain ⟨n, rfl⟩ := hw.asInt hb
  rcases hop with rfl | rfl | rfl | rfl <;> exact .ok .ofBool

theorem evalBinop_eq_sound {vt : ValueType} {op : BinOp} {ta tb : STy} {v w : Value}
    (hop : op = "=" ∨ op = "!=")
    (ha : ta.isSimple) (hb : tb.isSimple) (hv : HasDefinedSType ta v) (hw : HasDefinedSType tb w) :
    SoundResult (.ty .bool) (evalBinop vt op v w) := by
  rcases hop with rfl | rfl <;>
    simp only [evalBinop, hv.isScalar ha, hw.isScalar hb, Bool.and_self, ↓reduceIte] <;>
    exact .ok .ofBool

theorem ExprM.run_read {s : Store} : ReaderT.run (read : ExprM Store) s = .ok s := rfl

theorem callFunction_sound {ctx : Ctx} {s : Store} {f : ID} {p : ProcSem} {ps : List (Bool × Ty)}
    {ret : Ty} {vs : List Value} (hp : ctx.lookupProc? f = some p) (hf : FunOk s p ps ret)
    (hargs : HasParamTypes ps vs) : SoundResult (.ty ret) ((callFunction ctx f vs).run s) := by
  have hc := hf vs hargs
  simp only [callFunction, hp, ReaderT.run_bind, ExprM.run_read, liftM, ReaderT.run_monadLift,
    monadLift_self]
  change Sound _ (Except.ok s >>= _)
  simp only [bind, Except.bind]
  revert hc
  generalize (p.call (vs.map .val)).run' s = r
  intro hc
  cases hc with
  | returns h => exact .ok h
  | nonStatic h => exact .nonStatic h

/-! ## The check -/

section
variable {cfg : Config} {sc sc' : Scope}

theorem rootType_ok {x : ID} {t : STy} (h : ((rootType x).run sc).run cfg = .ok (t, sc')) :
    sc' = sc ∧ ∃ sym, sc.lookup x = some sym ∧
      (sym = .var t ∨ (∃ c, sym = .const c t) ∨ sym = .loop t ∨ sym = .val t) := by
  simp only [rootType, run_bind_ok, run_lookupSym_ok] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, h⟩ := h
  split at h <;> first | exact absurd h run_throw_ok | skip
  all_goals obtain ⟨rfl, rfl⟩ := run_pure_ok.mp h
  all_goals exact ⟨rfl, _, ‹_›, by simp⟩

theorem writeDesignator_ok {d : Designator} {t : STy}
    (h : ((writeDesignator d).run sc).run cfg = .ok (t, sc')) :
    ((typeOfDesignator d).run sc).run cfg = .ok (t, sc') := by
  obtain ⟨x, sels⟩ := d
  simp only [writeDesignator, typeOfDesignator, run_bind_ok] at h ⊢
  obtain ⟨rt, sc₁, hw, h⟩ := h
  refine ⟨rt, sc₁, ?_, h⟩
  simp only [writableType, rootType, run_bind_ok, run_lookupSym_ok] at hw ⊢
  obtain ⟨o, _, ⟨rfl, rfl⟩, hw⟩ := hw
  refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
  split at hw
  · rename_i heq; rw [heq]; exact hw
  all_goals exact absurd hw run_throw_ok

theorem checkCall_ok {f : ID} {n : Nat} {ps : List (Bool × Ty)} {t : Ty}
    (h : ((checkCall f n).run sc).run cfg = .ok ((ps, t), sc')) :
    sc' = sc ∧ sc.lookup f = some (.proc ps (some t)) ∧ ps.length = n := by
  simp only [checkCall, run_bind_ok, run_lookupSym_ok] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, h⟩ := h
  split at h <;> first | exact absurd h run_throw_ok | skip
  rename_i ps' t' hsym
  split at h
  · rename_i hn
    obtain ⟨hp, rfl⟩ := run_pure_ok.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    exact ⟨rfl, hsym, by simpa using hn⟩
  · obtain ⟨_, _, h, _⟩ := run_bind_ok.mp h
    exact absurd h run_throw_ok

end

/-! ## Inversion of the check

What a successful run of the check on each construct says about its parts. -/

/-- The typing of binary operators in `typeOf`. -/
inductive BinopTyped : BinOp → STy → STy → STy → Prop
  | logical : op = "&" ∨ op = "|" ∨ op = "->" → BinopTyped op (.ty .bool) (.ty .bool) (.ty .bool)
  | compare : op = "<" ∨ op = "<=" ∨ op = ">" ∨ op = ">=" → ta.isInt → tb.isInt →
      BinopTyped op ta tb (.ty .bool)
  | eq : op = "=" ∨ op = "!=" → ta.isSimple → tb.isSimple → BinopTyped op ta tb (.ty .bool)
  | arith : op = "+" ∨ op = "-" ∨ op = "*" ∨ op = "/" ∨ op = "%" → ta.isInt → tb.isInt →
      BinopTyped op ta tb .int

section
variable {cfg : Config} {sc sc' : Scope} {t : STy}

theorem typeOf_literal_ok {n : Int} (h : ((typeOf (.integerConst n)).run sc).run cfg = .ok (t, sc')) :
    cfg.valueType.fits n ∧ t = .int ∧ sc' = sc := by
  simp only [typeOf, run_read_bind, run_expect_bind_ok, run_pure_ok] at h
  obtain ⟨hf, rfl, rfl⟩ := h
  exact ⟨hf, rfl, rfl⟩

theorem typeOf_negLiteral_ok {n : Int}
    (h : ((typeOf (.unaryMinus (.integerConst n))).run sc).run cfg = .ok (t, sc')) :
    cfg.valueType.fits (-n) ∧ t = .int ∧ sc' = sc := by
  simp only [typeOf, run_read_bind, run_expect_bind_ok, run_pure_ok] at h
  obtain ⟨hf, rfl, rfl⟩ := h
  exact ⟨hf, rfl, rfl⟩

theorem typeOf_negation_ok {a : Expr} (h : ((typeOf (.negation a)).run sc).run cfg = .ok (t, sc')) :
    ((typeOf a).run sc).run cfg = .ok (.ty .bool, sc') ∧ t = .ty .bool := by
  simp only [typeOf] at h
  obtain ⟨ta, sc₁, ha, h⟩ := run_bind_ok.mp h
  simp only [expectBool, run_expect_bind_ok, run_pure_ok, beq_iff_eq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨ha, rfl⟩

theorem typeOf_unaryMinus_ok {a : Expr} (hne : ∀ n, a = .integerConst n → False)
    (h : ((typeOf (.unaryMinus a)).run sc).run cfg = .ok (t, sc')) :
    ∃ ta, ((typeOf a).run sc).run cfg = .ok (ta, sc') ∧ ta.isInt ∧ t = .int := by
  rw [typeOf.eq_10 _ hne] at h
  obtain ⟨ta, sc₁, ha, h⟩ := run_bind_ok.mp h
  simp only [expectInt, run_expect_bind_ok, run_pure_ok] at h
  obtain ⟨hi, rfl, rfl⟩ := h
  exact ⟨ta, ha, hi, rfl⟩

theorem typeOf_binop_ok {op : BinOp} {a b : Expr}
    (h : ((typeOf (.binop op a b)).run sc).run cfg = .ok (t, sc')) :
    ∃ ta tb sc₁, ((typeOf a).run sc).run cfg = .ok (ta, sc₁) ∧
      ((typeOf b).run sc₁).run cfg = .ok (tb, sc') ∧ BinopTyped op ta tb t := by
  simp only [typeOf] at h
  obtain ⟨ta, sc₁, ha, h⟩ := run_bind_ok.mp h
  obtain ⟨tb, sc₂, hb, h⟩ := run_bind_ok.mp h
  split at h
  all_goals first
    | exact absurd h run_throw_ok
    | simp only [expectBool, expectInt, run_expect_bind_ok, run_pure_ok, beq_iff_eq,
        Bool.and_eq_true] at h
  all_goals first
    | (obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact ⟨_, _, _, ha, hb, .logical (by simp)⟩)
    | (obtain ⟨⟨hia, hib⟩, rfl, rfl⟩ := h; exact ⟨_, _, _, ha, hb, .compare (by simp) hia hib⟩)
    | (obtain ⟨_, ⟨hsa, hsb⟩, rfl, rfl⟩ := h; exact ⟨_, _, _, ha, hb, .eq (by simp) hsa hsb⟩)
    | (obtain ⟨hia, hib, rfl, rfl⟩ := h; exact ⟨_, _, _, ha, hb, .arith (by simp) hia hib⟩)

theorem typeOf_conditional_ok {c a b : Expr}
    (h : ((typeOf (.conditional c a b)).run sc).run cfg = .ok (t, sc')) :
    ∃ tb sc₁ sc₂, ((typeOf c).run sc).run cfg = .ok (.ty .bool, sc₁) ∧
      ((typeOf a).run sc₁).run cfg = .ok (t, sc₂) ∧ ((typeOf b).run sc₂).run cfg = .ok (tb, sc') ∧
      t.coerces tb := by
  simp only [typeOf] at h
  obtain ⟨tc, sc₁, hc, h⟩ := run_bind_ok.mp h
  simp only [expectBool, run_expect_bind_ok, beq_iff_eq] at h
  obtain ⟨rfl, h⟩ := h
  obtain ⟨ta, sc₂, ha, h⟩ := run_bind_ok.mp h
  obtain ⟨tb, sc₃, hb, h⟩ := run_bind_ok.mp h
  simp only [run_expect_bind_ok, run_pure_ok] at h
  obtain ⟨hco, rfl, rfl⟩ := h
  exact ⟨tb, sc₁, sc₂, hc, ha, hb, hco⟩

/-- A call with a single designator argument is `isundefined` or a function call. -/
theorem typeOf_call1_ok {f : ID} {d : Designator}
    (h : ((typeOf (.call f [.designator d])).run sc).run cfg = .ok (t, sc')) :
    (f = "isundefined" ∧ sc.lookup f = none ∧ t = .ty .bool ∧
        ∃ td, ((typeOfDesignator d).run sc).run cfg = .ok (td, sc')) ∨
      (∃ isVar pt ret td, sc.lookup f = some (.proc [(isVar, pt)] (some ret)) ∧ t = .ty ret ∧
        ((typeOfDesignator d).run sc).run cfg = .ok (td, sc') ∧ td.coerces (.ty pt)) := by
  simp only [typeOf, run_lookupSym_bind] at h
  split at h
  · rename_i hb
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hb
    obtain ⟨td, sc₁, hd, h⟩ := run_bind_ok.mp h
    simp only [run_expect_bind_ok, run_pure_ok] at h
    obtain ⟨_, rfl, rfl⟩ := h
    exact .inl ⟨hb.1, hb.2, rfl, td, hd⟩
  · obtain ⟨⟨ps, ret⟩, sc₁, hcall, h⟩ := run_bind_ok.mp h
    obtain ⟨rfl, hsym, hlen⟩ := checkCall_ok hcall
    obtain ⟨⟨isVar, pt⟩, rfl⟩ : ∃ p, ps = [p] := by
      match ps, hlen with
      | [p], _ => exact ⟨p, rfl⟩
    refine .inr ⟨isVar, pt, ret, ?_⟩
    cases isVar
    · obtain ⟨td, sc₂, hd, h⟩ := run_bind_ok.mp h
      simp only [run_expect_bind_ok, run_pure_ok] at h
      obtain ⟨hco, rfl, rfl⟩ := h
      exact ⟨td, hsym, rfl, hd, hco⟩
    · obtain ⟨td, sc₂, hw, h⟩ := run_bind_ok.mp h
      simp only [run_expect_bind_ok, run_pure_ok, beq_iff_eq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨_, hsym, rfl, writeDesignator_ok hw, by simp [STy.coerces]⟩

theorem typeOf_call_ok {f : ID} {args : List Expr} (hne : ∀ d, args = [.designator d] → False)
    (h : ((typeOf (.call f args)).run sc).run cfg = .ok (t, sc')) :
    ∃ ps ret, sc.lookup f = some (.proc ps (some ret)) ∧ ps.length = args.length ∧
      ((checkArgs ps args).run sc).run cfg = .ok ((), sc') ∧ t = .ty ret := by
  rw [typeOf.eq_4 _ _ hne] at h
  simp only [run_lookupSym_bind] at h
  split at h
  · exact absurd h run_throw_bind_ok
  · obtain ⟨⟨ps, ret⟩, sc₁, hcall, hrest⟩ := run_bind_ok.mp h
    obtain ⟨rfl, hsym, hlen⟩ := checkCall_ok hcall
    obtain ⟨u, sc₂, hargs, hret⟩ := run_bind_ok.mp hrest
    obtain ⟨rfl, rfl⟩ := run_pure_ok.mp hret
    exact ⟨ps, ret, hsym, hlen, hargs, rfl⟩

theorem checkArgs_cons_ok {isVar : Bool} {pt : Ty} {ps : List (Bool × Ty)} {e : Expr}
    {es : List Expr} (h : ((checkArgs ((isVar, pt) :: ps) (e :: es)).run sc).run cfg = .ok ((), sc')) :
    ∃ te sc₁, ((typeOf e).run sc).run cfg = .ok (te, sc₁) ∧ te.coerces (.ty pt) ∧
      ((checkArgs ps es).run sc₁).run cfg = .ok ((), sc') := by
  cases isVar
  · rw [checkArgs.eq_3] at h
    obtain ⟨te, sc₁, he, h⟩ := run_bind_ok.mp h
    simp only [run_expect_bind_ok] at h
    exact ⟨te, sc₁, he, h.1, h.2⟩
  · by_cases hd : ∃ d, e = .designator d
    · obtain ⟨d, rfl⟩ := hd
      rw [checkArgs.eq_1] at h
      obtain ⟨td, sc₁, hw, h⟩ := run_bind_ok.mp h
      simp only [run_expect_bind_ok, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      exact ⟨_, sc₁, by simpa [typeOf] using writeDesignator_ok hw, by simp [STy.coerces], h⟩
    · rw [checkArgs.eq_2 _ _ _ _ fun d h => hd ⟨d, h⟩] at h
      exact absurd h run_throw_ok

theorem typeOfDesignator_ok {x : ID} {sels : List (ID ⊕ Expr)}
    (h : ((typeOfDesignator (.mk x sels)).run sc).run cfg = .ok (t, sc')) :
    ∃ sym rt, sc.lookup x = some sym ∧
      (sym = .var rt ∨ (∃ c, sym = .const c rt) ∨ sym = .loop rt ∨ sym = .val rt) ∧
      ((typeOfSelectors sels rt).run sc).run cfg = .ok (t, sc') := by
  simp only [typeOfDesignator] at h
  obtain ⟨rt, sc₁, hr, hsels⟩ := run_bind_ok.mp h
  obtain ⟨rfl, sym, hsym, hk⟩ := rootType_ok hr
  exact ⟨sym, rt, hsym, hk, hsels⟩

theorem typeOfSelectors_nil_ok {st : STy}
    (h : ((typeOfSelectors [] st).run sc).run cfg = .ok (t, sc')) : t = st ∧ sc' = sc := by
  simp only [typeOfSelectors, run_pure_ok] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem typeOfSelectors_field_ok {f : ID} {sels : List (ID ⊕ Expr)} {st : STy}
    (h : ((typeOfSelectors (.inl f :: sels) st).run sc).run cfg = .ok (t, sc')) :
    ∃ fts ft, st = .ty (.record fts) ∧ fts.lookup f = some ft ∧
      ((typeOfSelectors sels (.ty ft)).run sc).run cfg = .ok (t, sc') := by
  simp only [typeOfSelectors] at h
  split at h
  · split at h
    · exact ⟨_, _, rfl, ‹_›, h⟩
    · exact absurd h run_throw_ok
  · exact absurd h run_throw_ok

theorem typeOfSelectors_index_ok {e : Expr} {sels : List (ID ⊕ Expr)} {st : STy}
    (h : ((typeOfSelectors (.inr e :: sels) st).run sc).run cfg = .ok (t, sc')) :
    ∃ ti sc₁ idx elem, ((typeOf e).run sc).run cfg = .ok (ti, sc₁) ∧
      st = .ty (.array idx elem) ∧ ((typeOfSelectors sels (.ty elem)).run sc₁).run cfg = .ok (t, sc') := by
  simp only [typeOfSelectors] at h
  obtain ⟨ti, sc₁, he, h⟩ := run_bind_ok.mp h
  split at h
  · simp only [run_expect_bind_ok] at h
    exact ⟨ti, sc₁, _, _, he, rfl, h.2⟩
  · exact absurd h run_throw_ok

end

/-! ## Evaluation of each construct

The results of evaluating each construct, given those of its parts. -/

section
variable {ctx : Ctx} {x : ID}

theorem rootLoc?_var {n : Nat} {t : Ty} (h : ctx.lookup x = .ok (.var n t)) :
    rootLoc? ctx x = .ok (some ({ slot := n }, t)) := by
  unfold rootLoc?; rw [h]; rfl

theorem rootLoc?_alias {l : Loc} {t : Ty} (h : ctx.lookup x = .ok (.alias l t)) :
    rootLoc? ctx x = .ok (some (l, t)) := by
  unfold rootLoc?; rw [h]; rfl

theorem rootLoc?_val {v : Value} (h : ctx.lookup x = .ok (.val v)) : rootLoc? ctx x = .ok none := by
  unfold rootLoc?; rw [h]; rfl

end

theorem ExprM.asBool_run {m : ExprM Value} {s : Store} :
    (ExprM.asBool m).run s = m.run s >>= Value.asBool := rfl

theorem asBool_sound {r : Except Err Value} (h : SoundResult (.ty .bool) r) :
    Sound (fun _ => True) (r >>= Value.asBool) :=
  h.bind fun v hv => by obtain ⟨b, rfl⟩ := hv.asBool; exact .ok trivial

theorem ok_bind {ε α β : Type} {a : α} {f : α → Except ε β} : (Except.ok a >>= f) = f a := rfl

theorem Store.read_slot {s : Store} {n : Nat} {v : Value} (h : s.slot n = .ok v) :
    s.read { slot := n } = .ok v := by
  simp [Store.read, h, ok_bind, Value.get, pure, Except.pure]

theorem List.lookup_of_contains {es : List (Value × Value)} {i : Value}
    (h : (es.map (·.1)).contains i) : ∃ v, es.lookup i = some v := by
  induction es with
  | nil => simp at h
  | cons e es ih =>
    obtain ⟨k, w⟩ := e
    cases hik : i == k
    · simp only [List.map_cons, List.contains_cons, hik, Bool.false_or] at h
      simp only [List.lookup, hik]
      exact ih h
    · exact ⟨w, by simp [List.lookup, hik]⟩

theorem read_field {s : Store} {l : Loc} {fts : List (ID × Ty)} {f : ID} {ft : Ty}
    (hft : fts.lookup f = some ft) (hv : ∃ v, s.read l = .ok v ∧ HasType (.record fts) v) :
    ∃ v, s.read (l.appendField f) = .ok v ∧ HasType ft v := by
  obtain ⟨v, hr, hv⟩ := hv
  cases hv with
  | undef h => simp [Ty.isSimple] at h
  | record hfs =>
    obtain ⟨w, hw, hwt⟩ := hfs.lookup hft
    refine ⟨w, ?_, hwt⟩
    rw [Loc.appendField, Store.read_append, hr]
    simp [ok_bind, Value.get, lookupField, hw, pure, Except.pure]

theorem read_index {s : Store} {l : Loc} {idx elem : Ty} {i : Value}
    (hi : (idx.values.getD []).contains i)
    (hv : ∃ v, s.read l = .ok v ∧ HasType (.array idx elem) v) :
    ∃ v, s.read (l.appendIndex i) = .ok v ∧ HasType elem v := by
  obtain ⟨v, hr, hv⟩ := hv
  cases hv with
  | undef h => simp [Ty.isSimple] at h
  | array hidx hes =>
    rw [hidx] at hi
    obtain ⟨w, hw⟩ := List.lookup_of_contains hi
    obtain ⟨k, hk⟩ := List.mem_of_lookup hw
    refine ⟨w, ?_, hes _ hk⟩
    rw [Loc.appendIndex, Store.read_append, hr]
    simp [ok_bind, Value.get, lookupElem, hw, pure, Except.pure]

section
variable {ctx : Ctx} {s : Store}

theorem integerConst_sound {n : Int} (h : ctx.cfg.valueType.fits n) :
    SoundResult .int (((Expr.integerConst n).denote ctx).run s) := by
  simp only [Expr.denote, ReaderT.run_monadLift, monadLift_self]
  exact literal_sound h

theorem negLiteral_sound {n : Int} (h : ctx.cfg.valueType.fits (-n)) :
    SoundResult .int (((Expr.unaryMinus (.integerConst n)).denote ctx).run s) := by
  simp only [Expr.denote, ReaderT.run_monadLift, monadLift_self]
  exact literal_sound h

theorem designator_expr_sound {d : Designator} {t : STy}
    (hd : Sound (HasSType t) ((d.denote ctx).run s)) :
    SoundResult t (((Expr.designator d).denote ctx).run s) := by
  simp only [Expr.denote, ReaderT.run_bind, ReaderT.run_monadLift, monadLift_self, liftM]
  exact hd.bind fun _ hv => readDefined_sound hv

theorem negation_sound {e : Expr} (h : SoundResult (.ty .bool) ((e.denote ctx).run s)) :
    SoundResult (.ty .bool) ((e.negation.denote ctx).run s) := by
  simp only [Expr.denote, ReaderT.run_bind, ExprM.asBool_run, ReaderT.run_pure]
  exact (asBool_sound h).bind fun _ _ => .ok .ofBool

theorem unaryMinus_sound {e : Expr} {t : STy} (hne : ∀ n, e = .integerConst n → False)
    (ht : t.isInt) (h : SoundResult t ((e.denote ctx).run s)) :
    SoundResult .int ((e.unaryMinus.denote ctx).run s) := by
  rw [Expr.denote.eq_13 _ _ hne]
  simp only [ReaderT.run_bind, ReaderT.run_monadLift, monadLift_self, liftM]
  exact h.bind fun v hv => by
    obtain ⟨n, rfl⟩ := hv.asInt ht
    exact checkOverflow_sound

theorem binop_sound {op : BinOp} {e₁ e₂ : Expr} {ta tb t : STy} (ht : BinopTyped op ta tb t)
    (ha : SoundResult ta ((e₁.denote ctx).run s)) (hb : SoundResult tb ((e₂.denote ctx).run s)) :
    SoundResult t (((Expr.binop op e₁ e₂).denote ctx).run s) := by
  -- The strict operators evaluate both operands, then `evalBinop`.
  have strict (hop : op ≠ "&" ∧ op ≠ "|" ∧ op ≠ "->")
      (h : ∀ v w, HasDefinedSType ta v → HasDefinedSType tb w →
        SoundResult t (evalBinop ctx.cfg.valueType op v w)) :
      SoundResult t (((Expr.binop op e₁ e₂).denote ctx).run s) := by
    rw [Expr.denote.eq_10 _ _ _ _ hop.1 hop.2.1 hop.2.2]
    simp only [ReaderT.run_bind, ReaderT.run_monadLift, monadLift_self, liftM]
    exact ha.bind fun v hv => hb.bind fun w hw => h v w hv hw
  cases ht with
  | logical hop =>
    rcases hop with rfl | rfl | rfl <;>
      simp only [Expr.denote, ReaderT.run_bind, ExprM.asBool_run] <;>
      refine (asBool_sound ha).bind fun b _ => ?_ <;>
      cases b <;>
      simp only [Bool.false_eq_true, ↓reduceIte, ReaderT.run_bind, ExprM.asBool_run,
        ReaderT.run_pure] <;>
      first | exact .ok .ofBool | exact (asBool_sound hb).bind fun _ _ => .ok .ofBool
  | compare hop hia hib =>
    exact strict (by rcases hop with rfl | rfl | rfl | rfl <;> simp)
      fun _ _ hv hw => evalBinop_compare_sound hop hia hib hv hw
  | eq hop hsa hsb =>
    exact strict (by rcases hop with rfl | rfl <;> simp)
      fun _ _ hv hw => evalBinop_eq_sound hop hsa hsb hv hw
  | arith hop hia hib =>
    exact strict (by rcases hop with rfl | rfl | rfl | rfl | rfl <;> simp)
      fun _ _ hv hw => evalBinop_arith_sound hop hia hib hv hw

theorem conditional_sound {c e₁ e₂ : Expr} {ta tb : STy} (hco : ta.coerces tb)
    (hc : SoundResult (.ty .bool) ((c.denote ctx).run s))
    (ha : SoundResult ta ((e₁.denote ctx).run s)) (hb : SoundResult tb ((e₂.denote ctx).run s)) :
    SoundResult ta (((Expr.conditional c e₁ e₂).denote ctx).run s) := by
  simp only [Expr.denote, ReaderT.run_bind, ExprM.asBool_run]
  refine (asBool_sound hc).bind fun b _ => ?_
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact hb.mono fun _ h => h.coerce (STy.coerces_comm ▸ hco)
  · exact ha

theorem isundefined_sound {d : Designator} {td : STy}
    (hp : ctx.lookupProc? "isundefined" = none) (hd : Sound (HasSType td) ((d.denote ctx).run s)) :
    SoundResult (.ty .bool) (((Expr.call "isundefined" [.designator d]).denote ctx).run s) := by
  simp only [Expr.denote, ReaderT.run_bind, hp, Option.isNone_none, beq_self_eq_true,
    Bool.and_self, ↓reduceIte, ReaderT.run_pure]
  exact hd.bind fun _ _ => .ok .ofBool

theorem call1_sound {f : ID} {d : Designator} {p : ProcSem} {isVar : Bool} {pt ret : Ty}
    {td : STy} (hp : ctx.lookupProc? f = some p) (hf : FunOk s p [(isVar, pt)] ret)
    (hco : td.coerces (.ty pt)) (hd : Sound (HasSType td) ((d.denote ctx).run s)) :
    SoundResult (.ty ret) (((Expr.call f [.designator d]).denote ctx).run s) := by
  simp only [Expr.denote, ReaderT.run_bind, hp, Option.isNone_some, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, ReaderT.run_monadLift, monadLift_self, liftM]
  exact hd.bind fun v hv => (readDefined_sound hv).bind fun w hw =>
    callFunction_sound hp hf (.cons (hw.coerce hco) .nil)

theorem call_sound {f : ID} {args : List Expr} {p : ProcSem} {ps : List (Bool × Ty)} {ret : Ty}
    (hne : ∀ d, args = [.designator d] → False) (hp : ctx.lookupProc? f = some p)
    (hf : FunOk s p ps ret) (hargs : Sound (HasParamTypes ps) ((Expr.denoteList args ctx).run s)) :
    SoundResult (.ty ret) (((Expr.call f args).denote ctx).run s) := by
  rw [Expr.denote.eq_4 _ _ _ hne]
  simp only [ReaderT.run_bind]
  exact hargs.bind fun _ h => callFunction_sound hp hf h

theorem denoteList_cons_sound {e : Expr} {es : List Expr} {te : STy} {isVar : Bool} {pt : Ty}
    {ps : List (Bool × Ty)} (he : SoundResult te ((e.denote ctx).run s))
    (hco : te.coerces (.ty pt)) (hes : Sound (HasParamTypes ps) ((Expr.denoteList es ctx).run s)) :
    Sound (HasParamTypes ((isVar, pt) :: ps)) ((Expr.denoteList (e :: es) ctx).run s) := by
  simp only [Expr.denoteList, ReaderT.run_bind, ReaderT.run_pure]
  exact he.bind fun _ hv => hes.bind fun _ hvs => .ok (.cons (hv.coerce hco) hvs)

theorem designator_loc_sound {x : ID} {sels : List (ID ⊕ Expr)} {l : Loc} {ty : Ty} {t : STy}
    (hl : rootLoc? ctx x = .ok (some (l, ty)))
    (hsel : Sound (fun (l', ty') => t = .ty ty' ∧ ∃ v, s.read l' = .ok v ∧ HasType ty' v)
      ((selectLoc sels ctx l ty).run s)) :
    Sound (HasSType t) (((Designator.mk x sels).denote ctx).run s) := by
  simp only [Designator.denote, ReaderT.run_bind, ReaderT.run_monadLift, monadLift_self, liftM,
    hl, ok_bind, ExprM.run_read]
  exact hsel.bind fun ⟨_, _⟩ ⟨hrt, _, hr, hv⟩ => by
    subst hrt
    simp only [hr]
    exact .ok (.ty hv)

theorem designator_val_sound {x : ID} {sels : List (ID ⊕ Expr)} {v : Value} {rt t : STy}
    (hl : ctx.lookup x = .ok (.val v)) (hv : HasSType rt v)
    (hsel : Sound (fun ss => ∀ v, HasSType rt v → Sound (HasSType t) (v.get ss))
      ((evalSelectors sels ctx).run s)) :
    Sound (HasSType t) (((Designator.mk x sels).denote ctx).run s) := by
  simp only [Designator.denote, ReaderT.run_bind, ReaderT.run_monadLift, monadLift_self, liftM,
    rootLoc?_val hl, hl, ok_bind]
  exact hsel.bind fun _ hss => hss v hv

theorem evalSelectors_nil_sound {st : STy} :
    Sound (fun ss => ∀ v, HasSType st v → Sound (HasSType st) (v.get ss))
      ((evalSelectors [] ctx).run s) :=
  .ok fun _ hv => by simp only [Value.get]; exact .ok hv

theorem evalSelectors_field_sound {f : ID} {sels : List (ID ⊕ Expr)} {fts : List (ID × Ty)}
    {ft : Ty} {t : STy} (hft : fts.lookup f = some ft)
    (ih : Sound (fun ss => ∀ v, HasSType (.ty ft) v → Sound (HasSType t) (v.get ss))
      ((evalSelectors sels ctx).run s)) :
    Sound (fun ss => ∀ v, HasSType (.ty (.record fts)) v → Sound (HasSType t) (v.get ss))
      ((evalSelectors (.inl f :: sels) ctx).run s) := by
  simp only [evalSelectors, ReaderT.run_bind, ReaderT.run_pure]
  refine ih.bind fun _ hss => .ok fun v hv => ?_
  cases hv with
  | ty hv =>
    cases hv with
    | undef h => simp [Ty.isSimple] at h
    | record hfs =>
      simp only [Value.get]
      exact (lookupField_sound hfs hft).bind fun w hw => hss w (.ty hw)

theorem evalSelectors_index_sound {e : Expr} {sels : List (ID ⊕ Expr)} {idx elem : Ty}
    {ti t : STy} (he : SoundResult ti ((e.denote ctx).run s))
    (ih : Sound (fun ss => ∀ v, HasSType (.ty elem) v → Sound (HasSType t) (v.get ss))
      ((evalSelectors sels ctx).run s)) :
    Sound (fun ss => ∀ v, HasSType (.ty (.array idx elem)) v → Sound (HasSType t) (v.get ss))
      ((evalSelectors (.inr e :: sels) ctx).run s) := by
  simp only [evalSelectors, ReaderT.run_bind, ReaderT.run_pure]
  refine he.bind fun _ _ => ih.bind fun _ hss => .ok fun v hv => ?_
  cases hv with
  | ty hv =>
    cases hv with
    | undef h => simp [Ty.isSimple] at h
    | array _ hes =>
      simp only [Value.get]
      exact (lookupElem_sound hes).bind fun w hw => hss w (.ty hw)

theorem selectLoc_field_eq {f : ID} {sels : List (ID ⊕ Expr)} {l : Loc} {fts : List (ID × Ty)}
    {ft : Ty} (hft : fts.lookup f = some ft) :
    (selectLoc (.inl f :: sels) ctx l (.record fts)).run s =
      (selectLoc sels ctx (l.appendField f) ft).run s := by
  simp only [selectLoc, hft]

theorem selectLoc_index_sound {P : Loc × Ty → Prop} {e : Expr} {sels : List (ID ⊕ Expr)}
    {l : Loc} {idx elem : Ty} {ti : STy} (he : SoundResult ti ((e.denote ctx).run s))
    (hv : ∃ v, s.read l = .ok v ∧ HasType (.array idx elem) v)
    (ih : ∀ i, (∃ v, s.read (l.appendIndex i) = .ok v ∧ HasType elem v) →
      Sound P ((selectLoc sels ctx (l.appendIndex i) elem).run s)) :
    Sound P ((selectLoc (.inr e :: sels) ctx l (.array idx elem)).run s) := by
  simp only [selectLoc, ReaderT.run_bind, ReaderT.run_monadLift, monadLift_self, liftM]
  refine he.bind fun i _ => ?_
  unfold checkIndex
  split
  · exact ih i (read_index ‹_› hv)
  · exact .nonStatic (by simp)

end

/-! ## The theorem -/

/-- Also: the check does not change the scope of an expression without
quantifiers, which the induction needs to check the parts in the same scope. -/
theorem typeOf_sound_aux {cfg : Config} {sc : Scope} {s : Store} (e : Expr) (ctx : Ctx) :
    ∀ {t sc'}, e.QuantifierFree → Agrees cfg sc ctx s →
      ((typeOf e).run sc).run cfg = .ok (t, sc') →
      sc' = sc ∧ SoundResult t ((e.denote ctx).run s) := by
  induction e, ctx using Expr.denote.induct
    (motive_2 := fun _ _ => True) (motive_3 := fun _ _ => True) (motive_4 := fun _ _ => True)
    (motive_5 := fun es ctx => ∀ {ps sc'}, Expr.QuantifierFreeList es → Agrees cfg sc ctx s →
      ps.length = es.length → ((checkArgs ps es).run sc).run cfg = .ok ((), sc') →
      sc' = sc ∧ Sound (HasParamTypes ps) ((Expr.denoteList es ctx).run s))
    (motive_6 := fun d ctx => ∀ {t sc'}, d.QuantifierFree → Agrees cfg sc ctx s →
      ((typeOfDesignator d).run sc).run cfg = .ok (t, sc') →
      sc' = sc ∧ Sound (HasSType t) ((d.denote ctx).run s))
    (motive_7 := fun sels ctx => ∀ {st t sc'}, Designator.QuantifierFreeSels sels →
      Agrees cfg sc ctx s → ((typeOfSelectors sels st).run sc).run cfg = .ok (t, sc') →
      sc' = sc ∧ Sound (fun ss => ∀ v, HasSType st v → Sound (HasSType t) (v.get ss))
        ((evalSelectors sels ctx).run s))
    (motive_8 := fun sels ctx l ty => ∀ {t sc'}, Designator.QuantifierFreeSels sels →
      Agrees cfg sc ctx s → ((typeOfSelectors sels (.ty ty)).run sc).run cfg = .ok (t, sc') →
      sc' = sc ∧ ((∃ v, s.read l = .ok v ∧ HasType ty v) →
        Sound (fun (l', ty') => t = .ty ty' ∧ ∃ v, s.read l' = .ok v ∧ HasType ty' v)
          ((selectLoc sels ctx l ty).run s)))
  all_goals try trivial
  all_goals intros
  case case7 t sc' _ hag h =>
    obtain ⟨hf, rfl, rfl⟩ := typeOf_literal_ok h
    exact ⟨rfl, integerConst_sound (hag.cfg ▸ hf)⟩
  case case8 ih t sc' hq hag h =>
    simp only [Expr.QuantifierFree] at hq
    simp only [typeOf] at h
    obtain ⟨h₁, rd⟩ := ih hq hag h
    exact ⟨h₁, designator_expr_sound rd⟩
  case case9 ih t sc' hq hag h =>
    simp only [Expr.QuantifierFree, Expr.QuantifierFreeList, and_true] at hq
    rcases typeOf_call1_ok h with ⟨rfl, -, rfl, td, hd⟩ | ⟨isVar, pt, ret, td, hsym, rfl, hd, hco⟩
    · obtain ⟨h₁, rd⟩ := ih hq hag hd
      exact ⟨h₁, isundefined_sound hag.isundefinedNotDeclared rd⟩
    · obtain ⟨h₁, rd⟩ := ih hq hag hd
      cases hag.syms _ _ hsym with
      | function hp hf => exact ⟨h₁, call1_sound hp hf hco rd⟩
  case case10 hne ih t sc' hq hag h =>
    simp only [Expr.QuantifierFree] at hq
    obtain ⟨ps, ret, hsym, hlen, hargs, rfl⟩ := typeOf_call_ok hne h
    obtain ⟨h₁, ra⟩ := ih hq hag hlen hargs
    cases hag.syms _ _ hsym with
    | function hp hf => exact ⟨h₁, call_sound hne hp hf ra⟩
  case case11 hq _ _ | case12 hq _ _ => simp [Expr.QuantifierFree] at hq
  case case13 ih₁ ih₂ t sc' hq hag h | case14 ih₁ ih₂ t sc' hq hag h
      | case15 ih₁ ih₂ t sc' hq hag h | case16 ih₁ ih₂ t sc' hq hag h =>
    simp only [Expr.QuantifierFree] at hq
    obtain ⟨ta, tb, sc₁, ha, hb, ht⟩ := typeOf_binop_ok h
    obtain ⟨h₁, ra⟩ := ih₁ hq.1 hag ha
    subst sc₁
    obtain ⟨h₂, rb⟩ := ih₂ hq.2 hag hb
    exact ⟨h₂, binop_sound ht ra rb⟩
  case case17 ih t sc' hq hag h =>
    simp only [Expr.QuantifierFree] at hq
    obtain ⟨ha, rfl⟩ := typeOf_negation_ok h
    obtain ⟨h₁, ra⟩ := ih hq hag ha
    exact ⟨h₁, negation_sound ra⟩
  case case18 t sc' _ hag h =>
    obtain ⟨hf, rfl, rfl⟩ := typeOf_negLiteral_ok h
    exact ⟨rfl, negLiteral_sound (hag.cfg ▸ hf)⟩
  case case19 hne ih t sc' hq hag h =>
    simp only [Expr.QuantifierFree] at hq
    obtain ⟨ta, ha, hi, rfl⟩ := typeOf_unaryMinus_ok hne h
    obtain ⟨h₁, ra⟩ := ih hq hag ha
    exact ⟨h₁, unaryMinus_sound hne hi ra⟩
  case case20 ihc ih₁ ih₂ t sc' hq hag h =>
    simp only [Expr.QuantifierFree] at hq
    obtain ⟨tb, sc₁, sc₂, hc, ha, hb, hco⟩ := typeOf_conditional_ok h
    obtain ⟨h₁, rc⟩ := ihc hq.1 hag hc
    subst sc₁
    obtain ⟨h₂, ra⟩ := ih₁ hq.2.1 hag ha
    subst sc₂
    obtain ⟨h₃, rb⟩ := ih₂ hq.2.2 hag hb
    exact ⟨h₃, conditional_sound hco rc ra rb⟩
  case case21 x sels ctx ihl ihs t sc' hq hag h =>
    simp only [Designator.QuantifierFree] at hq
    obtain ⟨sym, rt, hsym, hk, hsels⟩ := typeOfDesignator_ok h
    have hok := hag.syms x sym hsym
    -- Variables and aliases are read through a location, the other names are values.
    rcases hk with rfl | ⟨c, rfl⟩ | rfl | rfl
    · cases hok with
      | var hl hs hv =>
        obtain ⟨h₁, rl⟩ := ihl _ _ hq hag hsels
        exact ⟨h₁, designator_loc_sound (rootLoc?_var hl) (rl ⟨_, Store.read_slot hs, hv⟩)⟩
      | alias hl hr hv =>
        obtain ⟨h₁, rl⟩ := ihl _ _ hq hag hsels
        exact ⟨h₁, designator_loc_sound (rootLoc?_alias hl) (rl ⟨_, hr, hv⟩)⟩
    all_goals
      obtain ⟨h₁, rs⟩ := ihs hq hag hsels
      cases hok
      exact ⟨h₁, designator_val_sound ‹_› ‹_› rs⟩
  case case27 ps sc' _ _ hlen h =>
    obtain rfl : ps = [] := List.eq_nil_of_length_eq_zero hlen
    exact ⟨(Prod.mk.inj (Except.ok.inj h)).2.symm, .ok .nil⟩
  case case28 ih ihs ps sc' hq hag hlen h =>
    simp only [Expr.QuantifierFreeList] at hq
    obtain ⟨⟨isVar, pt⟩, ps', rfl⟩ : ∃ p ps', ps = p :: ps' := by
      cases ps with
      | nil => simp at hlen
      | cons p ps => exact ⟨p, ps, rfl⟩
    obtain ⟨te, sc₁, he, hco, hrest⟩ := checkArgs_cons_ok h
    obtain ⟨h₁, re⟩ := ih hq.1 hag he
    subst sc₁
    obtain ⟨h₂, res⟩ := ihs hq.2 hag (by simpa using hlen) hrest
    exact ⟨h₂, denoteList_cons_sound re hco res⟩
  case case29 st t sc' _ _ h =>
    obtain ⟨rfl, rfl⟩ := typeOfSelectors_nil_ok h
    exact ⟨rfl, evalSelectors_nil_sound⟩
  case case30 ih st t sc' hq hag h =>
    simp only [Designator.QuantifierFreeSels] at hq
    obtain ⟨fts, ft, rfl, hft, hsels⟩ := typeOfSelectors_field_ok h
    obtain ⟨h₁, rs⟩ := ih hq hag hsels
    exact ⟨h₁, evalSelectors_field_sound hft rs⟩
  case case31 ihe ih st t sc' hq hag h =>
    simp only [Designator.QuantifierFreeSels] at hq
    obtain ⟨ti, sc₁, idx, elem, he, rfl, hsels⟩ := typeOfSelectors_index_ok h
    obtain ⟨h₁, re⟩ := ihe hq.1 hag he
    subst sc₁
    obtain ⟨h₂, rs⟩ := ih hq.2 hag hsels
    exact ⟨h₂, evalSelectors_index_sound re rs⟩
  case case32 t sc' _ _ h =>
    obtain ⟨rfl, rfl⟩ := typeOfSelectors_nil_ok h
    exact ⟨rfl, fun hv => .ok ⟨rfl, hv⟩⟩
  case case33 hft ih t sc' hq hag h =>
    simp only [Designator.QuantifierFreeSels] at hq
    obtain ⟨fts', ft', heq, hft', hsels⟩ := typeOfSelectors_field_ok h
    cases heq
    rw [hft] at hft'
    cases hft'
    obtain ⟨h₁, rs⟩ := ih hq hag hsels
    exact ⟨h₁, fun hv => by rw [selectLoc_field_eq hft]; exact rs (read_field hft hv)⟩
  case case34 hnone t sc' _ _ h =>
    obtain ⟨fts', ft', heq, hft', -⟩ := typeOfSelectors_field_ok h
    cases heq
    rw [hnone] at hft'
    cases hft'
  case case35 hnot t sc' _ _ h =>
    obtain ⟨fts', _, heq, -⟩ := typeOfSelectors_field_ok h
    cases heq
    exact (hnot _ rfl).elim
  case case36 ihe ih t sc' hq hag h =>
    simp only [Designator.QuantifierFreeSels] at hq
    obtain ⟨ti, sc₁, idx', elem', he, heq, hsels⟩ := typeOfSelectors_index_ok h
    cases heq
    obtain ⟨h₁, re⟩ := ihe hq.1 hag he
    subst sc₁
    obtain ⟨h₂, -⟩ := ih .undef hq.2 hag hsels
    exact ⟨h₂, fun hv => selectLoc_index_sound re hv fun i hvi => (ih i hq.2 hag hsels).2 hvi⟩
  case case37 hnot t sc' _ _ h =>
    obtain ⟨_, _, _, _, -, heq, -⟩ := typeOfSelectors_index_ok h
    cases heq
    exact (hnot _ _ rfl).elim

theorem typeOf_sound_quantifierFree {cfg : Config} {sc sc' : Scope} {ctx : Ctx} {s : Store}
    {e : Expr} {t : STy} (hq : e.QuantifierFree) (hag : Agrees cfg sc ctx s)
    (h : ((typeOf e).run sc).run cfg = .ok (t, sc')) :
    SoundResult t ((e.denote ctx).run s) :=
  (typeOf_sound_aux e ctx hq hag h).2

end WellFormed

end Murphi
