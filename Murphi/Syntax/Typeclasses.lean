import Murphi.Syntax.AST

namespace Murphi

mutual

def Decl.decEq (a b : Decl) : Decidable (a = b) :=
  match decEq a.ctorIdx b.ctorIdx with
  | isTrue h =>
    match a, b, h with
    | .const x e, .const y f, _ =>
      have := Expr.decEq e f
      decidable_of_iff (x = y ∧ e = f) (by simp)
    | .type x t, .type y u, _ =>
      have := TypeExpr.decEq t u
      decidable_of_iff (x = y ∧ t = u) (by simp)
    | .var xs t, .var ys u, _ =>
      have := TypeExpr.decEq t u
      decidable_of_iff (xs = ys ∧ t = u) (by simp)
  | isFalse h => isFalse fun e => h (e ▸ rfl)
termination_by structural a

def Decl.decEqList (as bs : List Decl) : Decidable (as = bs) :=
  match as, bs with
  | [], [] => isTrue rfl
  | a :: as, b :: bs =>
    have := Decl.decEq a b; have := Decl.decEqList as bs
    decidable_of_iff (a = b ∧ as = bs) (by simp)
  | [], _ :: _ | _ :: _, [] => isFalse (by simp)
termination_by structural as

def TypeExpr.decEq (a b : TypeExpr) : Decidable (a = b) :=
  match decEq a.ctorIdx b.ctorIdx with
  | isTrue h =>
    match a, b, h with
    | .previouslyDefined x, .previouslyDefined y, _ => decidable_of_iff (x = y) (by simp)
    | .integerSubrange lo hi, .integerSubrange lo' hi', _ =>
      have := Expr.decEq lo lo'; have := Expr.decEq hi hi'
      decidable_of_iff (lo = lo' ∧ hi = hi') (by simp)
    | .enum xs, .enum ys, _ => decidable_of_iff (xs = ys) (by simp)
    | .record ds, .record ds', _ =>
      have := Decl.decEqList ds ds'
      decidable_of_iff (ds = ds') (by simp)
    | .array i e, .array i' e', _ =>
      have := TypeExpr.decEq i i'; have := TypeExpr.decEq e e'
      decidable_of_iff (i = i' ∧ e = e') (by simp)
    | .scalarset n, .scalarset n', _ =>
      have := Expr.decEq n n'
      decidable_of_iff (n = n') (by simp)
  | isFalse h => isFalse fun e => h (e ▸ rfl)
termination_by structural a

def Formal.decEq (a b : Formal) : Decidable (a = b) :=
  match a, b with
  | .mk v xs t, .mk w ys u =>
    have := TypeExpr.decEq t u
    decidable_of_iff (v = w ∧ xs = ys ∧ t = u) (by simp)

def Formal.decEqList (as bs : List Formal) : Decidable (as = bs) :=
  match as, bs with
  | [], [] => isTrue rfl
  | a :: as, b :: bs =>
    have := Formal.decEq a b; have := Formal.decEqList as bs
    decidable_of_iff (a = b ∧ as = bs) (by simp)
  | [], _ :: _ | _ :: _, [] => isFalse (by simp)
termination_by structural as

def ProcDecl.decEq (a b : ProcDecl) : Decidable (a = b) :=
  match decEq a.ctorIdx b.ctorIdx with
  | isTrue h =>
    match a, b, h with
    | .procedure x fs ds ss, .procedure y fs' ds' ss', _ =>
      have := Formal.decEqList fs fs'; have := Decl.decEqList ds ds'
      have := Statement.decEqList ss ss'
      decidable_of_iff (x = y ∧ fs = fs' ∧ ds = ds' ∧ ss = ss') (by simp)
    | .function x fs t ds ss, .function y fs' t' ds' ss', _ =>
      have := Formal.decEqList fs fs'; have := TypeExpr.decEq t t'
      have := Decl.decEqList ds ds'; have := Statement.decEqList ss ss'
      decidable_of_iff (x = y ∧ fs = fs' ∧ t = t' ∧ ds = ds' ∧ ss = ss') (by simp)
  | isFalse h => isFalse fun e => h (e ▸ rfl)

def Expr.decEq (a b : Expr) : Decidable (a = b) :=
  match decEq a.ctorIdx b.ctorIdx with
  | isTrue h =>
    match a, b, h with
    | .designator d, .designator d', _ =>
      have := Designator.decEq d d'
      decidable_of_iff (d = d') (by simp)
    | .integerConst n, .integerConst m, _ => decidable_of_iff (n = m) (by simp)
    | .call f as, .call g bs, _ =>
      have := Expr.decEqList as bs
      decidable_of_iff (f = g ∧ as = bs) (by simp)
    | .universal q e, .universal q' e', _ =>
      have := Quantifier.decEq q q'; have := Expr.decEq e e'
      decidable_of_iff (q = q' ∧ e = e') (by simp)
    | .existential q e, .existential q' e', _ =>
      have := Quantifier.decEq q q'; have := Expr.decEq e e'
      decidable_of_iff (q = q' ∧ e = e') (by simp)
    | .binop o e₁ e₂, .binop p f₁ f₂, _ =>
      have := Expr.decEq e₁ f₁; have := Expr.decEq e₂ f₂
      decidable_of_iff (o = p ∧ e₁ = f₁ ∧ e₂ = f₂) (by simp)
    | .negation e, .negation f, _ =>
      have := Expr.decEq e f
      decidable_of_iff (e = f) (by simp)
    | .unaryMinus e, .unaryMinus f, _ =>
      have := Expr.decEq e f
      decidable_of_iff (e = f) (by simp)
    | .conditional c e₁ e₂, .conditional d f₁ f₂, _ =>
      have := Expr.decEq c d; have := Expr.decEq e₁ f₁; have := Expr.decEq e₂ f₂
      decidable_of_iff (c = d ∧ e₁ = f₁ ∧ e₂ = f₂) (by simp)
  | isFalse h => isFalse fun e => h (e ▸ rfl)
termination_by structural a

def Expr.decEqList (as bs : List Expr) : Decidable (as = bs) :=
  match as, bs with
  | [], [] => isTrue rfl
  | a :: as, b :: bs =>
    have := Expr.decEq a b; have := Expr.decEqList as bs
    decidable_of_iff (a = b ∧ as = bs) (by simp)
  | [], _ :: _ | _ :: _, [] => isFalse (by simp)
termination_by structural as

def Expr.decEqOption (a b : Option Expr) : Decidable (a = b) :=
  match a, b with
  | none, none => isTrue rfl
  | some e, some f =>
    have := Expr.decEq e f
    decidable_of_iff (e = f) (by simp)
  | none, some _ | some _, none => isFalse (by simp)
termination_by structural a

def Designator.decEq (a b : Designator) : Decidable (a = b) :=
  match a, b with
  | .mk x s, .mk y t =>
    have := Designator.decEqSels s t
    decidable_of_iff (x = y ∧ s = t) (by simp)
termination_by structural a

def Designator.decEqSels (as bs : List (ID ⊕ Expr)) : Decidable (as = bs) :=
  match as, bs with
  | [], [] => isTrue rfl
  | .inl x :: as, .inl y :: bs =>
    have := Designator.decEqSels as bs
    decidable_of_iff (x = y ∧ as = bs) (by simp)
  | .inr e :: as, .inr f :: bs =>
    have := Expr.decEq e f; have := Designator.decEqSels as bs
    decidable_of_iff (e = f ∧ as = bs) (by simp)
  | .inl _ :: _, .inr _ :: _ | .inr _ :: _, .inl _ :: _ => isFalse (by simp)
  | [], _ :: _ | _ :: _, [] => isFalse (by simp)
termination_by structural as

def Quantifier.decEq (a b : Quantifier) : Decidable (a = b) :=
  match decEq a.ctorIdx b.ctorIdx with
  | isTrue h =>
    match a, b, h with
    | .simple x t, .simple y u, _ =>
      have := TypeExpr.decEq t u
      decidable_of_iff (x = y ∧ t = u) (by simp)
    | .assign x lo hi st, .assign y lo' hi' st', _ =>
      have := Expr.decEq lo lo'; have := Expr.decEq hi hi'
      have := Expr.decEqOption st st'
      decidable_of_iff (x = y ∧ lo = lo' ∧ hi = hi' ∧ st = st') (by simp)
  | isFalse h => isFalse fun e => h (e ▸ rfl)
termination_by structural a

def Quantifier.decEqList (as bs : List Quantifier) : Decidable (as = bs) :=
  match as, bs with
  | [], [] => isTrue rfl
  | a :: as, b :: bs =>
    have := Quantifier.decEq a b; have := Quantifier.decEqList as bs
    decidable_of_iff (a = b ∧ as = bs) (by simp)
  | [], _ :: _ | _ :: _, [] => isFalse (by simp)
termination_by structural as

def Statement.decEq (a b : Statement) : Decidable (a = b) :=
  match decEq a.ctorIdx b.ctorIdx with
  | isTrue h =>
    match a, b, h with
    | .assignment d e, .assignment d' e', _ =>
      have := Designator.decEq d d'; have := Expr.decEq e e'
      decidable_of_iff (d = d' ∧ e = e') (by simp)
    | .ifstmt c ts eis es, .ifstmt c' ts' eis' es', _ =>
      have := Expr.decEq c c'; have := Statement.decEqList ts ts'
      have := Statement.decEqElsifs eis eis'; have := Statement.decEqList es es'
      decidable_of_iff (c = c' ∧ ts = ts' ∧ eis = eis' ∧ es = es') (by simp)
    | .switchstmt e cs es, .switchstmt e' cs' es', _ =>
      have := Expr.decEq e e'; have := Statement.decEqCases cs cs'
      have := Statement.decEqList es es'
      decidable_of_iff (e = e' ∧ cs = cs' ∧ es = es') (by simp)
    | .forstmt q ss, .forstmt q' ss', _ =>
      have := Quantifier.decEq q q'; have := Statement.decEqList ss ss'
      decidable_of_iff (q = q' ∧ ss = ss') (by simp)
    | .whilestmt e ss, .whilestmt e' ss', _ =>
      have := Expr.decEq e e'; have := Statement.decEqList ss ss'
      decidable_of_iff (e = e' ∧ ss = ss') (by simp)
    | .aliasstmt as ss, .aliasstmt as' ss', _ =>
      have := Alias.decEqList as as'; have := Statement.decEqList ss ss'
      decidable_of_iff (as = as' ∧ ss = ss') (by simp)
    | .proccall x es, .proccall y es', _ =>
      have := Expr.decEqList es es'
      decidable_of_iff (x = y ∧ es = es') (by simp)
    | .clearstmt d, .clearstmt d', _ =>
      have := Designator.decEq d d'
      decidable_of_iff (d = d') (by simp)
    | .errorstmt m, .errorstmt m', _ => decidable_of_iff (m = m') (by simp)
    | .assertstmt e m, .assertstmt e' m', _ =>
      have := Expr.decEq e e'
      decidable_of_iff (e = e' ∧ m = m') (by simp)
    | .assume e m, .assume e' m', _ =>
      have := Expr.decEq e e'
      decidable_of_iff (e = e' ∧ m = m') (by simp)
    | .cover e m, .cover e' m', _ =>
      have := Expr.decEq e e'
      decidable_of_iff (e = e' ∧ m = m') (by simp)
    | .putstmtexp e, .putstmtexp e', _ =>
      have := Expr.decEq e e'
      decidable_of_iff (e = e') (by simp)
    | .putstmtstr m, .putstmtstr m', _ => decidable_of_iff (m = m') (by simp)
    | .returnstmt e, .returnstmt e', _ =>
      have := Expr.decEqOption e e'
      decidable_of_iff (e = e') (by simp)
    | .undefine x, .undefine y, _ => decidable_of_iff (x = y) (by simp)
  | isFalse h => isFalse fun e => h (e ▸ rfl)
termination_by structural a

def Statement.decEqList (as bs : List Statement) : Decidable (as = bs) :=
  match as, bs with
  | [], [] => isTrue rfl
  | a :: as, b :: bs =>
    have := Statement.decEq a b; have := Statement.decEqList as bs
    decidable_of_iff (a = b ∧ as = bs) (by simp)
  | [], _ :: _ | _ :: _, [] => isFalse (by simp)
termination_by structural as

def Statement.decEqElsifs (as bs : List (Expr × List Statement)) : Decidable (as = bs) :=
  match as, bs with
  | [], [] => isTrue rfl
  | (c, ss) :: as, (c', ss') :: bs =>
    have := Expr.decEq c c'; have := Statement.decEqList ss ss'
    have := Statement.decEqElsifs as bs
    decidable_of_iff ((c = c' ∧ ss = ss') ∧ as = bs) (by simp)
  | [], _ :: _ | _ :: _, [] => isFalse (by simp)
termination_by structural as

def Statement.decEqCases (as bs : List (List Expr × List Statement)) : Decidable (as = bs) :=
  match as, bs with
  | [], [] => isTrue rfl
  | (es, ss) :: as, (es', ss') :: bs =>
    have := Expr.decEqList es es'; have := Statement.decEqList ss ss'
    have := Statement.decEqCases as bs
    decidable_of_iff ((es = es' ∧ ss = ss') ∧ as = bs) (by simp)
  | [], _ :: _ | _ :: _, [] => isFalse (by simp)
termination_by structural as

def Alias.decEq (a b : Alias) : Decidable (a = b) :=
  match a, b with
  | .mk x e, .mk y f =>
    have := Expr.decEq e f
    decidable_of_iff (x = y ∧ e = f) (by simp)

def Alias.decEqList (as bs : List Alias) : Decidable (as = bs) :=
  match as, bs with
  | [], [] => isTrue rfl
  | a :: as, b :: bs =>
    have := Alias.decEq a b; have := Alias.decEqList as bs
    decidable_of_iff (a = b ∧ as = bs) (by simp)
  | [], _ :: _ | _ :: _, [] => isFalse (by simp)
termination_by structural as

def Rule.decEq (a b : Rule) : Decidable (a = b) :=
  match decEq a.ctorIdx b.ctorIdx with
  | isTrue h =>
    match a, b, h with
    | .simplerule n g ds ss, .simplerule n' g' ds' ss', _ =>
      have := Expr.decEqOption g g'; have := Decl.decEqList ds ds'
      have := Statement.decEqList ss ss'
      decidable_of_iff (n = n' ∧ g = g' ∧ ds = ds' ∧ ss = ss') (by simp)
    | .startstate n ds ss, .startstate n' ds' ss', _ =>
      have := Decl.decEqList ds ds'; have := Statement.decEqList ss ss'
      decidable_of_iff (n = n' ∧ ds = ds' ∧ ss = ss') (by simp)
    | .invariant n e, .invariant n' e', _ =>
      have := Expr.decEq e e'
      decidable_of_iff (n = n' ∧ e = e') (by simp)
    | .assumption n e, .assumption n' e', _ =>
      have := Expr.decEq e e'
      decidable_of_iff (n = n' ∧ e = e') (by simp)
    | .cover n e, .cover n' e', _ =>
      have := Expr.decEq e e'
      decidable_of_iff (n = n' ∧ e = e') (by simp)
    | .liveness n e, .liveness n' e', _ =>
      have := Expr.decEq e e'
      decidable_of_iff (n = n' ∧ e = e') (by simp)
    | .ruleset qs rs, .ruleset qs' rs', _ =>
      have := Quantifier.decEqList qs qs'; have := Rule.decEqList rs rs'
      decidable_of_iff (qs = qs' ∧ rs = rs') (by simp)
    | .aliasrule as rs, .aliasrule as' rs', _ =>
      have := Alias.decEqList as as'; have := Rule.decEqList rs rs'
      decidable_of_iff (as = as' ∧ rs = rs') (by simp)
  | isFalse h => isFalse fun e => h (e ▸ rfl)
termination_by structural a

def Rule.decEqList (as bs : List Rule) : Decidable (as = bs) :=
  match as, bs with
  | [], [] => isTrue rfl
  | a :: as, b :: bs =>
    have := Rule.decEq a b; have := Rule.decEqList as bs
    decidable_of_iff (a = b ∧ as = bs) (by simp)
  | [], _ :: _ | _ :: _, [] => isFalse (by simp)
termination_by structural as

end

instance : DecidableEq Decl := Decl.decEq
instance : DecidableEq TypeExpr := TypeExpr.decEq
instance : DecidableEq Formal := Formal.decEq
instance : DecidableEq ProcDecl := ProcDecl.decEq
instance : DecidableEq Expr := Expr.decEq
instance : DecidableEq Designator := Designator.decEq
instance : DecidableEq Quantifier := Quantifier.decEq
instance : DecidableEq Statement := Statement.decEq
instance : DecidableEq Alias := Alias.decEq
instance : DecidableEq Rule := Rule.decEq
deriving instance DecidableEq for Program

end Murphi
