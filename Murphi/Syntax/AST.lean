namespace Murphi

abbrev ID := String
abbrev BinOp := String
-- Binops: ?: -> | & ! < <= = != >= > + - * / %

mutual

inductive Decl
  | const : ID → Expr → Decl
  | type  : ID → TypeExpr → Decl
  | var   : List ID → TypeExpr → Decl

inductive TypeExpr
  | previouslyDefined : ID → TypeExpr
  | integerSubrange : Expr → Expr → TypeExpr
  | enum : List ID → TypeExpr
  | record : List Decl → TypeExpr -- Note: this is more premissive than the grammar, should be ok though
  | array : TypeExpr → TypeExpr → TypeExpr
  | scalarset : Expr → TypeExpr
  deriving Inhabited

inductive Formal
  | mk : Bool → List ID → TypeExpr → Formal
  deriving Inhabited

inductive ProcDecl
  | procedure : ID → List Formal → List Decl → List Statement → ProcDecl
  | function : ID → List Formal → TypeExpr → List Decl → List Statement → ProcDecl
  deriving Inhabited

/-
 I have no idea what an "actual" is, the manual doesn't describe it either.
 Otherwise, the `call` constructor should be something like:

   | call : ID → List Actual → Expr
-/
inductive Expr
  | designator : Designator → Expr
  | integerConst : Int → Expr
  | call : ID → List Expr → Expr
  | universal : Quantifier → Expr → Expr
  | existential : Quantifier → Expr → Expr
  | binop : BinOp → Expr → Expr → Expr
  | negation : Expr → Expr
  | unaryMinus : Expr → Expr
  | conditional : Expr → Expr → Expr → Expr
  deriving Inhabited

inductive Designator
| mk : ID → List (ID ⊕ Expr) → Designator
deriving Inhabited

inductive Quantifier
  | simple : ID → TypeExpr → Quantifier
  | assign : ID → Expr → Expr → Option Expr → Quantifier
  deriving Inhabited

inductive Statement
  | assignment : Designator → Expr → Statement
  | ifstmt : Expr → List Statement → List (Expr × List Statement) → List Statement → Statement
  | switchstmt : Expr → List (List Expr × List Statement) → List Statement → Statement
  | forstmt : Quantifier → List Statement → Statement
  | whilestmt : Expr → List Statement → Statement
  | aliasstmt : List Alias → List Statement → Statement
  | proccall : ID → List Expr → Statement
  | clearstmt : Designator → Statement
  | errorstmt : String → Statement
  | assertstmt : Expr → String → Statement
  | assume : Expr → String → Statement
  | cover : Expr → String → Statement
  | putstmtexp : Expr → Statement
  | putstmtstr : String → Statement
  | returnstmt : Option Expr → Statement
  | undefine : ID → Statement
  deriving Inhabited

inductive Alias
  | mk : ID → Expr → Alias
  deriving Inhabited

inductive Rule
  | simplerule : Option String → Option Expr → List Decl → List Statement → Rule
  | startstate : Option String → List Decl → List Statement → Rule
  | invariant : Option String → Expr → Rule
  | assumption : Option String → Expr → Rule
  | cover : Option String → Expr → Rule
  | liveness : Option String → Expr → Rule
  | ruleset : List Quantifier → List Rule → Rule
  | aliasrule : List Alias → List Rule → Rule
  deriving Inhabited

end -- mutual

structure Program where
  /-- In the order of the source, as constants may refer to enum values. -/
  decls : List Decl
  procdecls  : List ProcDecl
  rules   : List Rule

def Designator.cons : Designator → (ID ⊕ Expr) → Designator
  | .mk id rest, new => Designator.mk id (rest ++ [new])

def Expr.appendCallArg : Expr → Expr → Expr
  | .call id args, newArg => .call id (args ++ [newArg])
  | expr, _ => expr

end Murphi
