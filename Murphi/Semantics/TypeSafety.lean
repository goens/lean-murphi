import Murphi.Semantics.WellFormed

/-!
# Type safety of expressions

The typing of the well-formedness check is sound for expressions: evaluating a
well-typed expression raises no `static` error, and its value has the type the
check computed. Calls are assumed to behave (`FunOk`): that functions do is a
property of statements.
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

/-- Arguments may be undefined (see `Expr.denoteArgs`). -/
inductive HasParamTypes : List (Bool × Ty) → List Value → Prop
  | nil : HasParamTypes [] []
  | cons : HasSType (.ty t) v → HasParamTypes ps vs →
      HasParamTypes ((isVar, t) :: ps) (v :: vs)

/-- On arguments of its parameter types, a function returns a value of its
result type or fails without a static error. -/
def FunOk (s : Store) (p : ProcSem) (params : List (Bool × Ty)) (ret : Ty) : Prop :=
  ∀ vs, HasParamTypes params vs → CallOk ret ((p.call (vs.map .val)).run' s)

inductive SymOk (ctx : Ctx) (s : Store) (x : ID) : Sym → Prop
  /-- Constants hold the value the check computed, if it computed one. -/
  | const : ctx.lookup x = .ok (.val v) → HasSType t v → (∀ w, c = some w → v = w) →
      SymOk ctx s x (.const c t)
  | loop : ctx.lookup x = .ok (.val v) → HasSType t v → SymOk ctx s x (.loop t)
  | val : ctx.lookup x = .ok (.val v) → HasSType t v → SymOk ctx s x (.val t)
  | var : ctx.lookup x = .ok (.var n t) → s.slot n = .ok v → HasType t v →
      SymOk ctx s x (.var (.ty t))
  | alias : ctx.lookup x = .ok (.alias l t) → s.read l = .ok v → HasType t v →
      SymOk ctx s x (.var (.ty t))
  | function : ctx.lookupProc? x = some p → FunOk s p ps ret → SymOk ctx s x (.proc ps (some ret))
  | procedure : SymOk ctx s x (.proc ps none)
  | type : ctx.lookupType x = .ok t → SymOk ctx s x (.type t)

structure Agrees (cfg : Config) (sc : Scope) (ctx : Ctx) (s : Store) : Prop where
  cfg : ctx.cfg = cfg
  syms : ∀ x sym, sc.lookup x = some sym → SymOk ctx s x sym
  isundefinedNotDeclared : ctx.lookupProc? "isundefined" = none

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

/-- Undefined values coerce too, but only to types (not to `.int`). -/
theorem HasSType.coerce_ty {t : Ty} (hc : a.coerces (.ty t)) (h : HasSType a v) :
    HasSType (.ty t) v := by
  simp only [STy.coerces, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
  rcases hc with ⟨ha, hb⟩ | rfl
  · obtain ⟨lo, hi, ht⟩ := (STy.isInt_cases hb).resolve_left (by simp)
    cases ht
    rcases STy.isInt_cases ha with rfl | ⟨_, _, rfl⟩
    · cases h; exact .ty .int
    · cases h with
      | ty h =>
        cases h with
        | undef => exact .ty (.undef rfl)
        | int => exact .ty .int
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
    Bool.false_eq_true, ↓reduceIte]
  exact hd.bind fun v hv => callFunction_sound hp hf (.cons (hv.coerce_ty hco) .nil)

theorem call_sound {f : ID} {args : List Expr} {p : ProcSem} {ps : List (Bool × Ty)} {ret : Ty}
    (hne : ∀ d, args = [.designator d] → False) (hp : ctx.lookupProc? f = some p)
    (hf : FunOk s p ps ret) (hargs : Sound (HasParamTypes ps) ((Expr.denoteArgs args ctx).run s)) :
    SoundResult (.ty ret) (((Expr.call f args).denote ctx).run s) := by
  rw [Expr.denote.eq_4 _ _ _ hne]
  simp only [ReaderT.run_bind]
  exact hargs.bind fun _ h => callFunction_sound hp hf h

theorem denoteArgs_designator_sound {d : Designator} {es : List Expr} {td : STy} {isVar : Bool}
    {pt : Ty} {ps : List (Bool × Ty)} (hd : Sound (HasSType td) ((d.denote ctx).run s))
    (hco : td.coerces (.ty pt)) (hes : Sound (HasParamTypes ps) ((Expr.denoteArgs es ctx).run s)) :
    Sound (HasParamTypes ((isVar, pt) :: ps))
      ((Expr.denoteArgs (.designator d :: es) ctx).run s) := by
  simp only [Expr.denoteArgs, ReaderT.run_bind, ReaderT.run_pure]
  exact hd.bind fun _ hv => hes.bind fun _ hvs => .ok (.cons (hv.coerce_ty hco) hvs)

theorem denoteArgs_cons_sound {e : Expr} {es : List Expr} {te : STy} {isVar : Bool} {pt : Ty}
    {ps : List (Bool × Ty)} (hne : ∀ d, e = .designator d → False)
    (he : SoundResult te ((e.denote ctx).run s))
    (hco : te.coerces (.ty pt)) (hes : Sound (HasParamTypes ps) ((Expr.denoteArgs es ctx).run s)) :
    Sound (HasParamTypes ((isVar, pt) :: ps)) ((Expr.denoteArgs (e :: es) ctx).run s) := by
  rw [Expr.denoteArgs.eq_3 _ _ _ hne]
  simp only [ReaderT.run_bind, ReaderT.run_pure]
  exact he.bind fun _ hv => hes.bind fun _ hvs => .ok (.cons (hv.hasType.coerce_ty hco) hvs)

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

/-! ## Scopes of quantifiers -/

theorem Scope.lookup_nil_cons {sc : Scope} {y : ID} : Scope.lookup ([] :: sc) y = sc.lookup y := by
  simp [Scope.lookup, List.findSome?_cons, List.lookup]

theorem Scope.lookup_single_cons {sc : Scope} {x y : ID} {sym : Sym} :
    Scope.lookup ([(x, sym)] :: sc) y = if y = x then some sym else sc.lookup y := by
  by_cases h : y = x
  · subst h; simp [Scope.lookup, List.lookup]
  · simp [Scope.lookup, List.lookup, beq_false_of_ne h, h]

theorem Ctx.lookup_bindVal_self {ctx : Ctx} {x : ID} {v : Value} :
    (ctx.bindVal x v).lookup x = .ok (.val v) := by
  simp [Ctx.bindVal, Ctx.bind, Ctx.lookup]; rfl

theorem Ctx.lookup_bindVal_ne {ctx : Ctx} {x y : ID} {v : Value} (h : y ≠ x) :
    (ctx.bindVal x v).lookup y = ctx.lookup y := by
  simp [Ctx.bindVal, Ctx.bind, Ctx.lookup, List.lookup, beq_false_of_ne h]

theorem SymOk.bindVal {ctx : Ctx} {s : Store} {x y : ID} {v : Value} {sym : Sym}
    (h : SymOk ctx s y sym) (hne : y ≠ x) : SymOk (ctx.bindVal x v) s y sym := by
  have hl := Ctx.lookup_bindVal_ne (ctx := ctx) (v := v) hne
  cases h with
  | const h₁ h₂ h₃ => exact .const (hl.trans h₁) h₂ h₃
  | loop h₁ h₂ => exact .loop (hl.trans h₁) h₂
  | val h₁ h₂ => exact .val (hl.trans h₁) h₂
  | var h₁ h₂ h₃ => exact .var (hl.trans h₁) h₂ h₃
  | alias h₁ h₂ h₃ => exact .alias (hl.trans h₁) h₂ h₃
  | function h₁ h₂ => exact .function h₁ h₂
  | procedure => exact .procedure
  | type h₁ => exact .type h₁

theorem Agrees.nil {cfg : Config} {sc : Scope} {ctx : Ctx} {s : Store}
    (h : Agrees cfg sc ctx s) : Agrees cfg ([] :: sc) ctx s where
  cfg := h.cfg
  syms x sym hx := h.syms x sym (Scope.lookup_nil_cons ▸ hx)
  isundefinedNotDeclared := h.isundefinedNotDeclared

/-- The scope and context in the body of a quantifier. -/
theorem Agrees.bindLoop {cfg : Config} {sc : Scope} {ctx : Ctx} {s : Store} {x : ID} {t : STy}
    {v : Value} (h : Agrees cfg sc ctx s) (hv : HasSType t v) :
    Agrees cfg ([(x, .loop t)] :: sc) (ctx.bindVal x v) s where
  cfg := h.cfg
  syms y sym hy := by
    rw [Scope.lookup_single_cons] at hy
    split at hy
    · subst_vars
      cases hy
      exact .loop Ctx.lookup_bindVal_self hv
    · exact (h.syms y sym hy).bindVal ‹_›
  isundefinedNotDeclared := h.isundefinedNotDeclared

/-! ## Inversion of the check on quantifiers and types -/

section
variable {α β : Type} {cfg : Config} {sc sc' : Scope}

theorem run_get_bind {f : Scope → CheckM β} :
    ((get >>= f).run sc).run cfg = ((f sc).run sc).run cfg := rfl

theorem run_modify_bind {g : Scope → Scope} {f : PUnit → CheckM β} :
    ((modify g >>= f).run sc).run cfg = ((f ()).run (g sc)).run cfg := rfl

theorem run_evalConst_bind {e : Expr} {f : Except Err Value → CheckM β} :
    ((evalConst e >>= f).run sc).run cfg =
      ((f ((e.denote (constCtx cfg sc)).run #[])).run sc).run cfg := rfl

theorem run_map_ok {f : α → β} {x : CheckM α} {b : β}
    (h : ((f <$> x).run sc).run cfg = .ok (b, sc')) :
    ∃ a sc₁, (x.run sc).run cfg = .ok (a, sc₁) ∧ b = f a := by
  rw [map_eq_pure_bind, run_bind_ok] at h
  obtain ⟨a, sc₁, hx, h⟩ := h
  exact ⟨a, sc₁, hx, (run_pure_ok.mp h).1.symm⟩

theorem inScope_ok {m : CheckM α} {a : α} (h : ((inScope m).run sc).run cfg = .ok (a, sc')) :
    ∃ sc₁, (m.run ([] :: sc)).run cfg = .ok (a, sc₁) ∧ sc' = sc₁.tail := by
  simp only [inScope, run_modify_bind] at h
  obtain ⟨b, sc₁, hm, h⟩ := run_bind_ok.mp h
  simp only [run_modify_bind, run_pure_ok] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨sc₁, hm, rfl⟩

theorem declareSym_nil_ok {x : ID} {sym : Sym}
    (h : ((declareSym x sym).run ([] :: sc)).run cfg = .ok ((), sc')) : sc' = [(x, sym)] :: sc := by
  unfold declareSym at h
  split at h
  · exact absurd h run_throw_ok
  · simp only [run_get_bind, List.lookup, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte] at h
    change Except.ok ((), _) = _ at h
    exact (Prod.mk.inj (Except.ok.inj h)).2.symm

theorem fold_ok {e : Expr} {o : Option Value} (h : ((fold e).run sc).run cfg = .ok (o, sc')) :
    sc' = sc := by
  simp only [fold, run_get_bind] at h
  split at h
  · exact (run_pure_ok.mp h).2.symm
  · simp only [run_evalConst_bind, run_pure_ok] at h
    exact h.2.symm

theorem foldInt_ok {e : Expr} {what : String} {n : Int}
    (h : ((foldInt e what).run sc).run cfg = .ok (n, sc')) :
    sc' = sc ∧ isConst sc e ∧ (e.denote (constCtx cfg sc)).run #[] = .ok (.int n) := by
  simp only [foldInt, run_get_bind] at h
  by_cases hc : isConst sc e
  · simp only [hc, ↓reduceIte, run_evalConst_bind] at h
    split at h
    · obtain ⟨rfl, rfl⟩ := run_pure_ok.mp h
      exact ⟨rfl, hc, ‹_›⟩
    all_goals exact absurd h run_throw_ok
  · simp only [hc] at h
    exact absurd h run_throw_bind_ok

/-- Checks that do not change the scope. -/
def ReadOnly (m : CheckM α) : Prop :=
  ∀ {cfg sc sc' a}, (m.run sc).run cfg = .ok (a, sc') → sc' = sc

theorem ReadOnly.pure {a : α} : ReadOnly (Pure.pure a : CheckM α) :=
  fun h => (run_pure_ok.mp h).2.symm

theorem ReadOnly.throw {msg : String} : ReadOnly (MonadExcept.throw msg : CheckM α) :=
  fun h => absurd h run_throw_ok

theorem ReadOnly.bind {m : CheckM α} {f : α → CheckM β} (hm : ReadOnly m)
    (hf : ∀ a, ReadOnly (f a)) : ReadOnly (m >>= f) := fun h => by
  obtain ⟨a, sc₁, ha, hb⟩ := run_bind_ok.mp h
  exact (hf a hb).trans (hm ha)

theorem ReadOnly.fold {e : Expr} : ReadOnly (WellFormed.fold e) := fold_ok

theorem checkStep_ok {lo hi : Expr} {step : Option Expr}
    (h : ((checkStep lo hi step).run sc).run cfg = .ok ((), sc')) : sc' = sc := by
  refine (?_ : ReadOnly (checkStep lo hi step)) h
  unfold checkStep
  dsimp only
  repeat' (first
    | exact ReadOnly.pure | exact ReadOnly.throw | exact ReadOnly.fold
    | refine ReadOnly.bind ?_ fun _ => ?_ | split)

theorem typeOf_quantifier_ok {q : Quantifier} {e e' : Expr} {t : STy}
    (he : e' = .universal q e ∨ e' = .existential q e)
    (h : ((typeOf e').run sc).run cfg = .ok (t, sc')) :
    ∃ sc₁ sc₂, ((checkQuantifier false q).run ([] :: sc)).run cfg = .ok ((), sc₁) ∧
      ((typeOf e).run sc₁).run cfg = .ok (.ty .bool, sc₂) ∧ t = .ty .bool ∧ sc' = sc₂.tail := by
  rcases he with rfl | rfl <;> simp only [typeOf] at h <;>
  · obtain ⟨sc₃, hb, rfl⟩ := inScope_ok h
    obtain ⟨_, sc₁, hq, hb⟩ := run_bind_ok.mp hb
    obtain ⟨te, sc₂, hte, hb⟩ := run_bind_ok.mp hb
    simp only [expectBool] at hb
    obtain ⟨hbool, hb⟩ := run_expect_bind_ok.mp hb
    obtain ⟨rfl, rfl⟩ := run_pure_ok.mp hb
    obtain rfl := beq_iff_eq.mp hbool
    exact ⟨sc₁, _, hq, hte, rfl, rfl⟩

theorem checkQuantifier_simple_ok {x : ID} {te : TypeExpr}
    (h : ((checkQuantifier false (.simple x te)).run sc).run cfg = .ok ((), sc')) :
    ∃ t sc₁, ((checkType te).run sc).run cfg = .ok (t, sc₁) ∧ t.isSimple ∧
      ((declareSym x (.loop (.ty t))).run sc₁).run cfg = .ok ((), sc') := by
  simp only [checkQuantifier] at h
  obtain ⟨t, sc₁, ht, h⟩ := run_bind_ok.mp h
  obtain ⟨hs, h⟩ := run_expect_bind_ok.mp h
  exact ⟨t, sc₁, ht, hs, h⟩

theorem checkQuantifier_assign_ok {x : ID} {lo hi : Expr} {step : Option Expr}
    (h : ((checkQuantifier false (.assign x lo hi step)).run sc).run cfg = .ok ((), sc')) :
    ∃ tl th sc₁ sc₂ sc₃ sc₄, ((typeOf lo).run sc).run cfg = .ok (tl, sc₁) ∧ tl.isInt ∧
      ((typeOf hi).run sc₁).run cfg = .ok (th, sc₂) ∧ th.isInt ∧
      (match step with
        | none => sc₃ = sc₂
        | some e => ∃ ts, ((typeOf e).run sc₂).run cfg = .ok (ts, sc₃) ∧ ts.isInt) ∧
      ((checkStep lo hi step).run sc₃).run cfg = .ok ((), sc₄) ∧
      ((declareSym x (.loop .int)).run sc₄).run cfg = .ok ((), sc') := by
  unfold checkQuantifier at h
  simp only [expectInt] at h
  obtain ⟨tl, sc₁, hl, h⟩ := run_bind_ok.mp h
  obtain ⟨hil, h⟩ := run_expect_bind_ok.mp h
  obtain ⟨th, sc₂, hh, h⟩ := run_bind_ok.mp h
  obtain ⟨hih, h⟩ := run_expect_bind_ok.mp h
  cases step with
  | none =>
    simp only [run_get_bind, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, sc₄, hst, hd⟩ := run_bind_ok.mp h
    exact ⟨tl, th, sc₁, sc₂, sc₂, sc₄, hl, hil, hh, hih, rfl, hst, hd⟩
  | some e =>
    obtain ⟨ts, sc₃, hs, h⟩ := run_bind_ok.mp h
    obtain ⟨his, h⟩ := run_expect_bind_ok.mp h
    simp only [run_get_bind, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, sc₄, hst, hd⟩ := run_bind_ok.mp h
    exact ⟨tl, th, sc₁, sc₂, sc₃, sc₄, hl, hil, hh, hih, ⟨ts, hs, his⟩, hst, hd⟩

theorem checkType_previouslyDefined_ok {x : ID} {t : Ty}
    (h : ((checkType (.previouslyDefined x)).run sc).run cfg = .ok (t, sc')) :
    sc.lookup x = some (.type t) ∧ sc' = sc := by
  simp only [checkType, run_lookupSym_bind] at h
  split at h
  · obtain ⟨rfl, rfl⟩ := run_pure_ok.mp h
    exact ⟨‹_›, rfl⟩
  · exact absurd h run_throw_ok

theorem checkType_range_ok {lo hi : Expr} {t : Ty}
    (h : ((checkType (.integerSubrange lo hi)).run sc).run cfg = .ok (t, sc')) :
    ∃ tl th sc₁ sc₂ sc₃ l u, ((typeOf lo).run sc).run cfg = .ok (tl, sc₁) ∧
      ((typeOf hi).run sc₁).run cfg = .ok (th, sc₂) ∧
      ((foldInt lo "the lower bound of a range").run sc₂).run cfg = .ok (l, sc₃) ∧
      ((foldInt hi "the upper bound of a range").run sc₃).run cfg = .ok (u, sc') ∧
      t = .range l u := by
  simp only [checkType, expectInt] at h
  obtain ⟨tl, sc₁, hl, h⟩ := run_bind_ok.mp h
  obtain ⟨-, h⟩ := run_expect_bind_ok.mp h
  obtain ⟨th, sc₂, hh, h⟩ := run_bind_ok.mp h
  obtain ⟨-, h⟩ := run_expect_bind_ok.mp h
  obtain ⟨l, sc₃, hfl, h⟩ := run_bind_ok.mp h
  obtain ⟨u, sc₄, hfu, h⟩ := run_bind_ok.mp h
  split at h
  · exact absurd h run_throw_bind_ok
  · obtain ⟨rfl, rfl⟩ := run_pure_ok.mp h
    exact ⟨tl, th, sc₁, sc₂, sc₃, l, u, hl, hh, hfl, hfu, rfl⟩

theorem checkType_scalarset_ok {n : Expr} {t : Ty}
    (h : ((checkType (.scalarset n)).run sc).run cfg = .ok (t, sc')) :
    ∃ tn sc₁ k, ((typeOf n).run sc).run cfg = .ok (tn, sc₁) ∧
      ((foldInt n "the bound of a scalarset").run sc₁).run cfg = .ok (k, sc') ∧ 0 < k ∧
      t = .scalarset k.toNat := by
  simp only [checkType, expectInt] at h
  obtain ⟨tn, sc₁, hn, h⟩ := run_bind_ok.mp h
  obtain ⟨-, h⟩ := run_expect_bind_ok.mp h
  obtain ⟨k, sc₂, hk, h⟩ := run_bind_ok.mp h
  split at h
  · obtain ⟨rfl, rfl⟩ := run_pure_ok.mp h
    exact ⟨tn, sc₁, k, hn, hk, ‹_›, rfl⟩
  · exact absurd h run_throw_bind_ok

/-- Records and arrays are not simple. -/
theorem checkType_compound_ok {te : TypeExpr} {t : Ty}
    (hte : (∃ ds, te = .record ds) ∨ ∃ idx elem, te = .array idx elem)
    (h : ((checkType te).run sc).run cfg = .ok (t, sc')) : t.isSimple = false := by
  rcases hte with ⟨ds, rfl⟩ | ⟨idx, elem, rfl⟩ <;> simp only [checkType] at h
  · obtain ⟨_, _, -, rfl⟩ := run_map_ok h
    rfl
  · obtain ⟨_, _, -, h⟩ := run_bind_ok.mp h
    obtain ⟨-, h⟩ := run_expect_bind_ok.mp h
    obtain ⟨_, _, -, h⟩ := run_bind_ok.mp h
    obtain ⟨rfl, -⟩ := run_pure_ok.mp h
    rfl

end

/-! ## Constant expressions

The check evaluates constant expressions in `constCtx`, the semantics in the
context of the program. -/

theorem Scope.lookup_flatten {sc : Scope} {x : ID} : sc.flatten.lookup x = sc.lookup x := by
  induction sc with
  | nil => rfl
  | cons f sc ih =>
    simp only [List.flatten_cons, List.lookup_append, ih, Scope.lookup, List.findSome?_cons]
    cases f.lookup x <;> rfl

theorem lookup_map_constValue {l : List (ID × Sym)} {x : ID} :
    (l.map fun (y, s) => (y, Binding.val s.constValue)).lookup x =
      (l.lookup x).map fun s => .val s.constValue := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨y, s⟩ := p
    by_cases h : x = y
    · subst h; simp [List.lookup]
    · simp [List.lookup, beq_false_of_ne h, ih]

theorem constCtx_lookup {cfg : Config} {sc : Scope} {x : ID} {sym : Sym}
    (h : sc.lookup x = some sym) : (constCtx cfg sc).lookup x = .ok (.val sym.constValue) := by
  simp only [Ctx.lookup, constCtx, lookup_map_constValue, Scope.lookup_flatten, h, Option.map_some]
  rfl

theorem designator_val_run {ctx : Ctx} {s : Store} {x : ID} {v : Value}
    (hl : ctx.lookup x = .ok (.val v)) :
    ((Expr.designator (.mk x [])).denote ctx).run s = v.readDefined := by
  simp only [Expr.denote, Designator.denote, ReaderT.run_bind, ReaderT.run_monadLift,
    monadLift_self, liftM, rootLoc?_val hl, hl, ok_bind, evalSelectors]
  rfl

/-- `r₂` has every successful result of `r₁`. -/
def Refines {α : Type} (r₁ r₂ : Except Err α) : Prop := ∀ a, r₁ = .ok a → r₂ = .ok a

theorem Refines.refl {α : Type} {r : Except Err α} : Refines r r := fun _ h => h

theorem Refines.bind {α β : Type} {r₁ r₂ : Except Err α} {f₁ f₂ : α → Except Err β}
    (hr : Refines r₁ r₂) (hf : ∀ a, Refines (f₁ a) (f₂ a)) : Refines (r₁ >>= f₁) (r₂ >>= f₂) := by
  intro b h
  cases r₁ with
  | error => exact nomatch h
  | ok a => rw [hr a rfl]; exact hf a b h

/-- A constant whose value the check could not compute is undefined in
`constCtx`, so a successful evaluation there does not read it. -/
theorem constEval_refines {cfg : Config} {sc : Scope} {ctx : Ctx} {s : Store} (e : Expr)
    (hag : Agrees cfg sc ctx s) (hc : isConst sc e) :
    Refines ((e.denote (constCtx cfg sc)).run #[]) ((e.denote ctx).run #[]) := by
  generalize hcc : constCtx cfg sc = cc
  revert hcc hc
  induction e, cc using Expr.denote.induct
    (motive_2 := fun _ _ => True) (motive_3 := fun _ _ => True) (motive_4 := fun _ _ => True)
    (motive_5 := fun _ _ => True) (motive_6 := fun _ _ => True) (motive_7 := fun _ _ => True)
    (motive_8 := fun _ _ _ _ => True)
  all_goals try trivial
  all_goals intros
  case case7 hc hcc | case18 hc hcc =>
    subst hcc
    simp only [Expr.denote, ReaderT.run_monadLift, monadLift_self, hag.cfg]
    exact .refl
  case case8 d _ _ hc hcc =>
    subst hcc
    obtain ⟨x, sels⟩ := d
    cases sels with
    | cons => simp [isConst] at hc
    | nil =>
      obtain ⟨c, t, hx⟩ : ∃ c t, sc.lookup x = some (.const c t) := by
        simp only [isConst] at hc
        split at hc
        · exact ⟨_, _, ‹_›⟩
        · simp at hc
      cases hag.syms x _ hx with
      | const hl _ hw =>
        rw [designator_val_run (constCtx_lookup hx), designator_val_run hl]
        cases c with
        | none => exact fun _ h => nomatch h
        | some w => rw [hw w rfl]; exact .refl
  case case9 hc _ | case10 hc _ | case11 hc _ | case12 hc _ => simp [isConst] at hc
  case case13 ih₁ ih₂ hc hcc | case14 ih₁ ih₂ hc hcc | case15 ih₁ ih₂ hc hcc =>
    subst hcc
    simp only [isConst, Bool.and_eq_true] at hc
    simp only [Expr.denote, ReaderT.run_bind, ExprM.asBool_run]
    refine ((ih₁ hc.1 rfl).bind fun _ => .refl).bind fun b => ?_
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, ReaderT.run_bind, ExprM.asBool_run,
      ReaderT.run_pure]
    all_goals first | exact .refl | exact ((ih₂ hc.2 rfl).bind fun _ => .refl).bind fun _ => .refl
  case case16 h₁ h₂ h₃ ih₁ ih₂ hc hcc =>
    subst hcc
    simp only [isConst, Bool.and_eq_true] at hc
    rw [Expr.denote.eq_10 _ _ _ _ h₁ h₂ h₃, Expr.denote.eq_10 _ _ _ _ h₁ h₂ h₃]
    simp only [ReaderT.run_bind, ReaderT.run_monadLift, monadLift_self, liftM, hag.cfg]
    exact (ih₁ hc.1 rfl).bind fun _ => (ih₂ hc.2 rfl).bind fun _ => .refl
  case case17 ih hc hcc =>
    subst hcc
    simp only [isConst] at hc
    simp only [Expr.denote, ReaderT.run_bind, ExprM.asBool_run, ReaderT.run_pure]
    exact ((ih hc rfl).bind fun _ => .refl).bind fun _ => .refl
  case case19 hne ih hc hcc =>
    subst hcc
    simp only [isConst] at hc
    rw [Expr.denote.eq_13 _ _ hne, Expr.denote.eq_13 _ _ hne]
    simp only [ReaderT.run_bind, ReaderT.run_monadLift, monadLift_self, liftM, hag.cfg]
    exact (ih hc rfl).bind fun _ => .refl
  case case20 ihc ih₁ ih₂ hc hcc =>
    subst hcc
    simp only [isConst, Bool.and_eq_true] at hc
    simp only [Expr.denote, ReaderT.run_bind, ExprM.asBool_run]
    refine ((ihc hc.1.1 rfl).bind fun _ => .refl).bind fun b => ?_
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ih₂ hc.2 rfl
    · exact ih₁ hc.1.2 rfl

theorem constEval_ok {cfg : Config} {sc : Scope} {ctx : Ctx} {s : Store} {e : Expr} {n : Int}
    (hag : Agrees cfg sc ctx s) (hc : isConst sc e)
    (h : (e.denote (constCtx cfg sc)).run #[] = .ok (.int n)) :
    (e.denote ctx).run #[] = .ok (.int n) :=
  constEval_refines e hag hc _ h

/-! ## Evaluation of quantifiers and types -/

theorem Ty.values_hasType {t : Ty} (ht : t.isSimple) :
    ∃ vs, t.values = some vs ∧ ∀ v ∈ vs, HasType t v := by
  cases t with
  | bool => exact ⟨_, rfl, by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ (rfl | rfl) <;> exact .bool⟩
  | range => exact ⟨_, rfl, by simp only [List.mem_map]; rintro _ ⟨_, _, rfl⟩; exact .int⟩
  | enum => exact ⟨_, rfl, by simp only [List.mem_map]; rintro _ ⟨_, hc, rfl⟩; exact .enum hc⟩
  | scalarset =>
    exact ⟨_, rfl, by simp only [List.mem_map, List.mem_range]; rintro _ ⟨_, hi, rfl⟩; exact .scalar hi⟩
  | record | array => simp [Ty.isSimple] at ht

theorem rangeValues_sound {lo hi : Int} {step : Option Int} :
    Sound (fun vs => ∀ v ∈ vs, HasSType .int v) (rangeValues lo hi step) := by
  unfold rangeValues
  dsimp only
  generalize step.getD _ = st
  split
  · exact .nonStatic (by simp)
  · split
    · exact .nonStatic (by simp)
    · refine .ok ?_
      simp only [List.mem_map]
      rintro _ ⟨_, _, rfl⟩
      exact .int

theorem Sound.map_bool {r : Except Err Bool} (h : Sound (fun _ => True) r) :
    SoundResult (.ty .bool) (Value.bool <$> r) := by
  cases h with
  | ok => exact .ok .ofBool
  | nonStatic h => exact .nonStatic h

section
variable {ctx : Ctx} {s : Store}

theorem allM_sound {f : Value → ExprM Bool} {vs : List Value}
    (h : ∀ v ∈ vs, Sound (fun _ => True) ((f v).run s)) : Sound (fun _ => True) ((vs.allM f).run s) := by
  induction vs with
  | nil => exact .ok trivial
  | cons v vs ih =>
    simp only [List.allM, ReaderT.run_bind]
    refine (h v (by simp)).bind fun b _ => ?_
    cases b
    · exact .ok trivial
    · exact ih fun w hw => h w (by simp [hw])

theorem anyM_sound {f : Value → ExprM Bool} {vs : List Value}
    (h : ∀ v ∈ vs, Sound (fun _ => True) ((f v).run s)) : Sound (fun _ => True) ((vs.anyM f).run s) := by
  induction vs with
  | nil => exact .ok trivial
  | cons v vs ih =>
    simp only [List.anyM, ReaderT.run_bind]
    refine (h v (by simp)).bind fun b _ => ?_
    cases b
    · exact ih fun w hw => h w (by simp [hw])
    · exact .ok trivial

theorem quantifier_sound {q : Quantifier} {e e' : Expr} {x : ID} {t : STy}
    (he : e' = .universal q e ∨ e' = .existential q e)
    (hq : Sound (fun r => r.1 = x ∧ ∀ v ∈ r.2, HasSType t v) ((q.denote ctx).run s))
    (hb : ∀ v, HasSType t v → SoundResult (.ty .bool) ((e.denote (ctx.bindVal x v)).run s)) :
    SoundResult (.ty .bool) ((e'.denote ctx).run s) := by
  have hbody {vs : List Value} (hvs : ∀ v ∈ vs, HasSType t v) (v : Value) (hv : v ∈ vs) :
      Sound (fun _ => True) (((e.denote (ctx.bindVal x v)).asBool).run s) := by
    rw [ExprM.asBool_run]
    exact asBool_sound (hb v (hvs v hv))
  rcases he with rfl | rfl <;> simp only [Expr.denote, ReaderT.run_bind, ReaderT.run_map] <;>
    refine hq.bind fun ⟨y, vs⟩ ⟨hy, hvs⟩ => ?_ <;> obtain rfl : y = x := hy
  · exact (allM_sound (hbody hvs)).map_bool
  · exact (anyM_sound (hbody hvs)).map_bool

theorem simple_quantifier_sound {x : ID} {te : TypeExpr} {t : Ty} (hte : te.denote ctx = .ok t)
    (ht : t.isSimple) :
    Sound (fun r => r.1 = x ∧ ∀ v ∈ r.2, HasSType (.ty t) v)
      (((Quantifier.simple x te).denote ctx).run s) := by
  obtain ⟨vs, hvs, hall⟩ := Ty.values_hasType ht
  simp only [Quantifier.denote, ReaderT.run_bind, ReaderT.run_monadLift, monadLift_self, liftM,
    hte, ok_bind, hvs]
  exact .ok ⟨rfl, fun v hv => .ty (hall v hv)⟩

theorem assign_quantifier_sound {x : ID} {lo hi : Expr} {step : Option Expr} {tl th : STy}
    (hil : tl.isInt) (hih : th.isInt)
    (hlo : SoundResult tl ((lo.denote ctx).run s)) (hhi : SoundResult th ((hi.denote ctx).run s))
    (hstep : ∀ e, step = some e → ∃ ts, ts.isInt ∧ SoundResult ts ((e.denote ctx).run s)) :
    Sound (fun r => r.1 = x ∧ ∀ v ∈ r.2, HasSType .int v)
      (((Quantifier.assign x lo hi step).denote ctx).run s) := by
  simp only [Quantifier.denote, ReaderT.run_bind, ReaderT.run_monadLift, monadLift_self, liftM]
  refine hlo.bind fun v hv => ?_
  obtain ⟨l, rfl⟩ := hv.asInt hil
  refine Sound.bind (P := fun _ => True) (.ok trivial) fun _ _ => ?_
  refine hhi.bind fun w hw => ?_
  obtain ⟨u, rfl⟩ := hw.asInt hih
  refine Sound.bind (P := fun _ => True) (.ok trivial) fun _ _ => ?_
  cases step with
  | none =>
    simp only [ReaderT.run_bind, ReaderT.run_pure, ReaderT.run_monadLift, monadLift_self, pure_bind]
    exact rangeValues_sound.bind fun vs hvs => .ok ⟨rfl, hvs⟩
  | some e =>
    obtain ⟨ts, hts, rs⟩ := hstep e rfl
    simp only [ReaderT.run_bind, ReaderT.run_map, ReaderT.run_pure, ReaderT.run_monadLift,
      monadLift_self]
    refine rs.bind fun v hv => ?_
    obtain ⟨n, rfl⟩ := hv.asInt hts
    exact Sound.bind (P := fun _ => True) (.ok trivial) fun _ _ =>
      rangeValues_sound.bind fun vs hvs => .ok ⟨rfl, hvs⟩

end

theorem range_denote {ctx : Ctx} {lo hi : Expr} {l u : Int}
    (hl : (lo.denote ctx).run #[] = .ok (.int l)) (hu : (hi.denote ctx).run #[] = .ok (.int u)) :
    (TypeExpr.integerSubrange lo hi).denote ctx = .ok (.range l u) := by
  simp only [TypeExpr.denote, hl, hu]
  rfl

theorem scalarset_denote {ctx : Ctx} {n : Expr} {k : Int}
    (hn : (n.denote ctx).run #[] = .ok (.int k)) (hk : 0 < k) :
    (TypeExpr.scalarset n).denote ctx = .ok (.scalarset k.toNat) := by
  simp only [TypeExpr.denote, hn, ok_bind, Value.asInt, pure_bind, hk, ↓reduceIte]
  rfl

/-! ## The theorem -/

/-- Also: the check does not change the scope of an expression, which the
induction needs to check the parts in the same scope. Quantifiers are checked
in a scope with their variable, and types (`motive_3`) only where they are
simple. -/
theorem typeOf_sound_aux {cfg : Config} {s : Store} (e : Expr) (ctx : Ctx) :
    ∀ {sc t sc'}, Agrees cfg sc ctx s → ((typeOf e).run sc).run cfg = .ok (t, sc') →
      sc' = sc ∧ SoundResult t ((e.denote ctx).run s) := by
  induction e, ctx using Expr.denote.induct
    (motive_2 := fun q ctx => ∀ {sc sc'}, Agrees cfg sc ctx s →
      ((checkQuantifier false q).run ([] :: sc)).run cfg = .ok ((), sc') →
      ∃ x t, sc' = [(x, .loop t)] :: sc ∧ (∃ v, HasSType t v) ∧
        Sound (fun r => r.1 = x ∧ ∀ v ∈ r.2, HasSType t v) ((q.denote ctx).run s))
    (motive_3 := fun te ctx => ∀ {sc t sc'}, Agrees cfg sc ctx s →
      ((checkType te).run sc).run cfg = .ok (t, sc') → t.isSimple →
      sc' = sc ∧ te.denote ctx = .ok t)
    (motive_4 := fun _ _ => True)
    (motive_5 := fun es ctx => ∀ {sc ps sc'}, Agrees cfg sc ctx s →
      ps.length = es.length → ((checkArgs ps es).run sc).run cfg = .ok ((), sc') →
      sc' = sc ∧ Sound (HasParamTypes ps) ((Expr.denoteArgs es ctx).run s))
    (motive_6 := fun d ctx => ∀ {sc t sc'}, Agrees cfg sc ctx s →
      ((typeOfDesignator d).run sc).run cfg = .ok (t, sc') →
      sc' = sc ∧ Sound (HasSType t) ((d.denote ctx).run s))
    (motive_7 := fun sels ctx => ∀ {sc st t sc'}, Agrees cfg sc ctx s →
      ((typeOfSelectors sels st).run sc).run cfg = .ok (t, sc') →
      sc' = sc ∧ Sound (fun ss => ∀ v, HasSType st v → Sound (HasSType t) (v.get ss))
        ((evalSelectors sels ctx).run s))
    (motive_8 := fun sels ctx l ty => ∀ {sc t sc'}, Agrees cfg sc ctx s →
      ((typeOfSelectors sels (.ty ty)).run sc).run cfg = .ok (t, sc') →
      sc' = sc ∧ ((∃ v, s.read l = .ok v ∧ HasType ty v) →
        Sound (fun (l', ty') => t = .ty ty' ∧ ∃ v, s.read l' = .ok v ∧ HasType ty' v)
          ((selectLoc sels ctx l ty).run s)))
  all_goals try trivial
  all_goals intros
  case case7 sc t sc' hag h =>
    obtain ⟨hf, rfl, rfl⟩ := typeOf_literal_ok h
    exact ⟨rfl, integerConst_sound (hag.cfg ▸ hf)⟩
  case case8 ih sc t sc' hag h =>
    simp only [typeOf] at h
    obtain ⟨h₁, rd⟩ := ih hag h
    exact ⟨h₁, designator_expr_sound rd⟩
  case case9 ih sc t sc' hag h =>
    rcases typeOf_call1_ok h with ⟨rfl, -, rfl, td, hd⟩ | ⟨isVar, pt, ret, td, hsym, rfl, hd, hco⟩
    · obtain ⟨h₁, rd⟩ := ih hag hd
      exact ⟨h₁, isundefined_sound hag.isundefinedNotDeclared rd⟩
    · obtain ⟨h₁, rd⟩ := ih hag hd
      cases hag.syms _ _ hsym with
      | function hp hf => exact ⟨h₁, call1_sound hp hf hco rd⟩
  case case10 hne ih sc t sc' hag h =>
    obtain ⟨ps, ret, hsym, hlen, hargs, rfl⟩ := typeOf_call_ok hne h
    obtain ⟨h₁, ra⟩ := ih hag hlen hargs
    cases hag.syms _ _ hsym with
    | function hp hf => exact ⟨h₁, call_sound hne hp hf ra⟩
  case case11 ihq ihe sc t sc' hag h | case12 ihq ihe sc t sc' hag h =>
    obtain ⟨sc₁, sc₂, hq, he, rfl, rfl⟩ :=
      typeOf_quantifier_ok (by first | exact .inl rfl | exact .inr rfl) h
    obtain ⟨x, tq, rfl, ⟨w, hw⟩, rq⟩ := ihq hag hq
    -- The body is checked in the scope of the variable, and evaluated for each of its values.
    obtain ⟨rfl, -⟩ := ihe x w (hag.bindLoop hw) he
    exact ⟨rfl, quantifier_sound (by first | exact .inl rfl | exact .inr rfl) rq
      fun v hv => (ihe x v (hag.bindLoop hv) he).2⟩
  case case13 ih₁ ih₂ sc t sc' hag h | case14 ih₁ ih₂ sc t sc' hag h
      | case15 ih₁ ih₂ sc t sc' hag h | case16 ih₁ ih₂ sc t sc' hag h =>
    obtain ⟨ta, tb, sc₁, ha, hb, ht⟩ := typeOf_binop_ok h
    obtain ⟨h₁, ra⟩ := ih₁ hag ha
    subst sc₁
    obtain ⟨h₂, rb⟩ := ih₂ hag hb
    exact ⟨h₂, binop_sound ht ra rb⟩
  case case17 ih sc t sc' hag h =>
    obtain ⟨ha, rfl⟩ := typeOf_negation_ok h
    obtain ⟨h₁, ra⟩ := ih hag ha
    exact ⟨h₁, negation_sound ra⟩
  case case18 sc t sc' hag h =>
    obtain ⟨hf, rfl, rfl⟩ := typeOf_negLiteral_ok h
    exact ⟨rfl, negLiteral_sound (hag.cfg ▸ hf)⟩
  case case19 hne ih sc t sc' hag h =>
    obtain ⟨ta, ha, hi, rfl⟩ := typeOf_unaryMinus_ok hne h
    obtain ⟨h₁, ra⟩ := ih hag ha
    exact ⟨h₁, unaryMinus_sound hne hi ra⟩
  case case20 ihc ih₁ ih₂ sc t sc' hag h =>
    obtain ⟨tb, sc₁, sc₂, hc, ha, hb, hco⟩ := typeOf_conditional_ok h
    obtain ⟨h₁, rc⟩ := ihc hag hc
    subst sc₁
    obtain ⟨h₂, ra⟩ := ih₁ hag ha
    subst sc₂
    obtain ⟨h₃, rb⟩ := ih₂ hag hb
    exact ⟨h₃, conditional_sound hco rc ra rb⟩
  case case21 x sels ctx ihl ihs sc t sc' hag h =>
    obtain ⟨sym, rt, hsym, hk, hsels⟩ := typeOfDesignator_ok h
    have hok := hag.syms x sym hsym
    -- Variables and aliases are read through a location, the other names are values.
    rcases hk with rfl | ⟨c, rfl⟩ | rfl | rfl
    · cases hok with
      | var hl hs hv =>
        obtain ⟨h₁, rl⟩ := ihl _ _ hag hsels
        exact ⟨h₁, designator_loc_sound (rootLoc?_var hl) (rl ⟨_, Store.read_slot hs, hv⟩)⟩
      | alias hl hr hv =>
        obtain ⟨h₁, rl⟩ := ihl _ _ hag hsels
        exact ⟨h₁, designator_loc_sound (rootLoc?_alias hl) (rl ⟨_, hr, hv⟩)⟩
    all_goals
      obtain ⟨h₁, rs⟩ := ihs hag hsels
      cases hok
      exact ⟨h₁, designator_val_sound ‹_› ‹_› rs⟩
  case case27 sc ps sc' _ hlen h =>
    obtain rfl : ps = [] := List.eq_nil_of_length_eq_zero hlen
    exact ⟨(Prod.mk.inj (Except.ok.inj h)).2.symm, .ok .nil⟩
  case case28 ih ihs sc ps sc' hag hlen h =>
    obtain ⟨⟨isVar, pt⟩, ps', rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain ⟨te, sc₁, he, hco, hrest⟩ := checkArgs_cons_ok h
    simp only [typeOf] at he
    obtain ⟨h₁, rd⟩ := ih hag he
    subst sc₁
    obtain ⟨h₂, res⟩ := ihs hag (by simpa using hlen) hrest
    exact ⟨h₂, denoteArgs_designator_sound rd hco res⟩
  case case29 hne ih ihs sc ps sc' hag hlen h =>
    obtain ⟨⟨isVar, pt⟩, ps', rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain ⟨te, sc₁, he, hco, hrest⟩ := checkArgs_cons_ok h
    obtain ⟨h₁, re⟩ := ih hag he
    subst sc₁
    obtain ⟨h₂, res⟩ := ihs hag (by simpa using hlen) hrest
    exact ⟨h₂, denoteArgs_cons_sound hne re hco res⟩
  case case30 sc st t sc' _ h =>
    obtain ⟨rfl, rfl⟩ := typeOfSelectors_nil_ok h
    exact ⟨rfl, evalSelectors_nil_sound⟩
  case case31 ih sc st t sc' hag h =>
    obtain ⟨fts, ft, rfl, hft, hsels⟩ := typeOfSelectors_field_ok h
    obtain ⟨h₁, rs⟩ := ih hag hsels
    exact ⟨h₁, evalSelectors_field_sound hft rs⟩
  case case32 ihe ih sc st t sc' hag h =>
    obtain ⟨ti, sc₁, idx, elem, he, rfl, hsels⟩ := typeOfSelectors_index_ok h
    obtain ⟨h₁, re⟩ := ihe hag he
    subst sc₁
    obtain ⟨h₂, rs⟩ := ih hag hsels
    exact ⟨h₂, evalSelectors_index_sound re rs⟩
  case case33 sc t sc' _ h =>
    obtain ⟨rfl, rfl⟩ := typeOfSelectors_nil_ok h
    exact ⟨rfl, fun hv => .ok ⟨rfl, hv⟩⟩
  case case34 hft ih sc t sc' hag h =>
    obtain ⟨fts', ft', heq, hft', hsels⟩ := typeOfSelectors_field_ok h
    cases heq
    rw [hft] at hft'
    cases hft'
    obtain ⟨h₁, rs⟩ := ih hag hsels
    exact ⟨h₁, fun hv => by rw [selectLoc_field_eq hft]; exact rs (read_field hft hv)⟩
  case case35 hnone sc t sc' _ h =>
    obtain ⟨fts', ft', heq, hft', -⟩ := typeOfSelectors_field_ok h
    cases heq
    rw [hnone] at hft'
    cases hft'
  case case36 hnot sc t sc' _ h =>
    obtain ⟨fts', _, heq, -⟩ := typeOfSelectors_field_ok h
    cases heq
    exact (hnot _ rfl).elim
  case case37 ihe ih sc t sc' hag h =>
    obtain ⟨ti, sc₁, idx', elem', he, heq, hsels⟩ := typeOfSelectors_index_ok h
    cases heq
    obtain ⟨h₁, re⟩ := ihe hag he
    subst sc₁
    obtain ⟨h₂, -⟩ := ih .undef hag hsels
    exact ⟨h₂, fun hv => selectLoc_index_sound re hv fun i hvi => (ih i hag hsels).2 hvi⟩
  case case38 hnot sc t sc' _ h =>
    obtain ⟨_, _, _, _, -, heq, -⟩ := typeOfSelectors_index_ok h
    cases heq
    exact (hnot _ _ rfl).elim
  case case1 x ctx sc t sc' hag h _ =>
    obtain ⟨hx, rfl⟩ := checkType_previouslyDefined_ok h
    cases hag.syms x _ hx with
    | type hl => exact ⟨rfl, hl⟩
  case case2 ihl ihh sc t sc' hag h _ =>
    obtain ⟨tl, th, sc₁, sc₂, sc₃, l, u, hl, hh, hfl, hfu, rfl⟩ := checkType_range_ok h
    obtain ⟨rfl, -⟩ := ihl hag hl
    obtain ⟨rfl, -⟩ := ihh hag hh
    obtain ⟨rfl, hcl, hel⟩ := foldInt_ok hfl
    obtain ⟨rfl, hcu, heu⟩ := foldInt_ok hfu
    exact ⟨rfl, range_denote (constEval_ok hag hcl hel) (constEval_ok hag hcu heu)⟩
  case case3 sc t sc' _ h _ =>
    simp only [checkType] at h
    obtain ⟨rfl, rfl⟩ := run_pure_ok.mp h
    exact ⟨rfl, rfl⟩
  case case4 sc t sc' _ h hs =>
    simp [checkType_compound_ok (.inl ⟨_, rfl⟩) h] at hs
  case case5 sc t sc' _ h hs =>
    simp [checkType_compound_ok (.inr ⟨_, _, rfl⟩) h] at hs
  case case6 ihn sc t sc' hag h _ =>
    obtain ⟨tn, sc₁, k, hn, hk, hpos, rfl⟩ := checkType_scalarset_ok h
    obtain ⟨rfl, -⟩ := ihn hag hn
    obtain ⟨rfl, hc, he⟩ := foldInt_ok hk
    exact ⟨rfl, scalarset_denote (constEval_ok hag hc he) hpos⟩
  case case22 ih sc sc' hag h =>
    obtain ⟨t, sc₁, ht, hs, hd⟩ := checkQuantifier_simple_ok h
    obtain ⟨rfl, hte⟩ := ih hag.nil ht hs
    exact ⟨_, _, declareSym_nil_ok hd, ⟨_, .ty (.undef hs)⟩, simple_quantifier_sound hte hs⟩
  case case23 x lo hi step ctx ihl ihh ihs sc sc' hag h =>
    obtain ⟨tl, th, sc₁, sc₂, sc₃, sc₄, hl, hil, hh, hih, hs, hst, hd⟩ :=
      checkQuantifier_assign_ok h
    obtain ⟨rfl, rl⟩ := ihl hag.nil hl
    obtain ⟨rfl, rh⟩ := ihh hag.nil hh
    have hstep : sc₃ = [] :: sc ∧
        ∀ e, step = some e → ∃ ts, ts.isInt ∧ SoundResult ts ((e.denote ctx).run s) := by
      cases step with
      | none => exact ⟨hs, fun _ h => nomatch h⟩
      | some e =>
        obtain ⟨ts, hts, hi⟩ := hs
        obtain ⟨rfl, rs⟩ := ihs hag.nil hts
        exact ⟨rfl, fun _ h => by cases h; exact ⟨ts, hi, rs⟩⟩
    obtain ⟨rfl, hstep⟩ := hstep
    obtain rfl := checkStep_ok hst
    exact ⟨_, _, declareSym_nil_ok hd, ⟨.int 0, .int⟩,
      assign_quantifier_sound hil hih rl rh hstep⟩

theorem typeOf_sound {cfg : Config} {sc sc' : Scope} {ctx : Ctx} {s : Store} {e : Expr} {t : STy}
    (hag : Agrees cfg sc ctx s) (h : ((typeOf e).run sc).run cfg = .ok (t, sc')) :
    SoundResult t ((e.denote ctx).run s) :=
  (typeOf_sound_aux e ctx hag h).2

end WellFormed

end Murphi
