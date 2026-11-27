import Murphi.Semantics.Core

namespace Murphi

/-- The procedures and functions in scope never return an undefined value. -/
def Ctx.ReturnsDefined (ctx : Ctx) : Prop :=
  ∀ f p, ctx.lookupProc? f = some p →
    ∀ args s v ms s', (p.call args).run s = .ok ((some v, ms), s') → v ≠ .undef

theorem Value.readDefined_ne_undef {v w : Value} (h : v.readDefined = .ok w) : w ≠ .undef := by
  unfold Value.readDefined at h
  cases v <;> simp [Value.isUndef, Except.pure_eq_ok, throw, throwThe, MonadExceptOf.throw] at h <;>
    simp [← h]

theorem checkOverflow_ne_undef {vt op n v} (h : checkOverflow vt op n = .ok v) : v ≠ .undef := by
  unfold checkOverflow at h
  split at h <;> simp [Except.pure_eq_ok, throw, throwThe, MonadExceptOf.throw] at h
  simp [← h]

theorem literal_ne_undef {vt n v} (h : literal vt n = .ok v) : v ≠ .undef := by
  unfold literal at h
  split at h <;> simp [Except.map_eq_ok, Except.pure_eq_ok, throw, throwThe, MonadExceptOf.throw] at h
  simp [← h]

theorem evalBinop_ne_undef {vt op v w r} (h : evalBinop vt op v w = .ok r) : r ≠ .undef := by
  unfold evalBinop checkOverflow at h
  split at h
  all_goals simp [Except.bind_eq_ok, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  all_goals
    try obtain ⟨_, _, _, _, h⟩ := h
    repeat' split at h
    all_goals (try simp [bind, Except.bind] at h); all_goals (try (subst h; simp))

theorem callFunction_ne_undef {ctx : Ctx} {f vs s v} (hctx : ctx.ReturnsDefined)
    (h : (callFunction ctx f vs).run s = .ok v) : v ≠ .undef := by
  unfold callFunction at h
  split at h
  · rename_i p hp
    simp only [liftM, monadLift, MonadLift.monadLift, StateT.run', ReaderT.run_bind,
      Except.bind_eq_ok] at h
    obtain ⟨a, ha, b, hb, h⟩ := h
    obtain rfl : s = a := Except.ok.inj ha
    simp only [ReaderT.run] at hb
    cases hr : p.call (vs.map .val) s with
    | error e => simp [hr, Functor.map, Except.map] at hb
    | ok r =>
      obtain ⟨⟨o, ms⟩, s'⟩ := r
      simp only [hr, Functor.map, Except.map, Except.ok.injEq] at hb
      subst hb
      cases o with
      | none => simp [ReaderT.run, throw, throwThe, MonadExceptOf.throw] at h
      | some w =>
        simp [ReaderT.run, pure, ReaderT.pure, Except.pure] at h
        subst h
        exact hctx f p hp _ _ _ _ _ hr
  · simp [throw, throwThe, MonadExceptOf.throw, ReaderT.run] at h

/-- Expressions only read the store through designators, which check that the
value read is defined, so they never evaluate to an undefined value. -/
theorem Expr.denote_ne_undef {e : Expr} {ctx : Ctx} {s : Store} {v : Value}
    (hctx : ctx.ReturnsDefined) (h : (e.denote ctx).run s = .ok v) : v ≠ .undef := by
  induction e, ctx using Expr.denote.induct
    (motive_2 := fun _ _ => True) (motive_3 := fun _ _ => True) (motive_4 := fun _ _ => True)
    (motive_5 := fun _ _ => True) (motive_6 := fun _ _ => True) (motive_7 := fun _ _ => True)
    (motive_8 := fun _ _ _ _ => True) generalizing s v
  all_goals try trivial
  all_goals simp [Expr.denote, Except.bind_eq_ok, Except.map_eq_ok, Except.pure_eq_ok, *] at h
  -- Most cases produce a boolean, which cannot be undefined.
  all_goals try (rintro rfl; simp at h; done)
  case case7 => exact literal_ne_undef h
  case case8 => obtain ⟨_, _, h⟩ := h; exact Value.readDefined_ne_undef h
  case case9 =>
    obtain ⟨_, _, h⟩ := h
    split at h
    · simp [Except.pure_eq_ok] at h; simp [← h]
    · simp [Except.bind_eq_ok, liftM, monadLift, MonadLift.monadLift] at h
      obtain ⟨_, _, h⟩ := h
      exact callFunction_ne_undef hctx h
  case case10 => obtain ⟨_, _, h⟩ := h; exact callFunction_ne_undef hctx h
  case case16 => obtain ⟨_, _, _, _, h⟩ := h; exact evalBinop_ne_undef h
  case case18 => exact literal_ne_undef h
  case case19 => obtain ⟨_, _, _, _, h⟩ := h; exact checkOverflow_ne_undef h
  case case20 _ _ _ _ _ ih₁ ih₂ =>
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · exact ih₂ hctx h
    · exact ih₁ hctx h

/-- By induction on `n`: a function's return value is the value of the
expression in its `return`, evaluated in the previous approximation (see
`Expr.denote_ne_undef`). -/
theorem procApprox_returnsDefined {ctx : Ctx} {ps : List ProcDecl} {n : Nat}
    {env : List (ID × ProcSem)} (h : procApprox ctx ps n = .ok env) :
    { ctx with procs := env }.ReturnsDefined :=
  sorry

end Murphi
