import Murphi.Syntax.AST

open Std (Format)

namespace Murphi

/-- A line break that a `group` never turns into a space. -/
private def br : Format := .text "\n"

private def sep (s : String) (fs : List Format) : Format := Format.joinSep fs (.text s)

/-- Statements or declarations, one per line, each followed by `;`. -/
private def block (fs : List Format) : Format :=
  .nest 2 (.join (fs.map (br ++ · ++ ";")))

/-- The precedence of a binary operator and of its operands, as in `EDSL.lean`. -/
private def binopPrec : BinOp → Nat × Nat × Nat
  | "*" | "/" | "%" => (80, 80, 81)
  | "+" | "-" => (70, 70, 71)
  | "<" | "<=" | ">" | ">=" | "=" | "!=" => (60, 61, 61)
  | "&" => (40, 40, 41)
  | "|" => (30, 30, 31)
  | "->" => (20, 21, 21)
  | _ => (0, max_prec, max_prec)

mutual
private partial def typeExprFmt : TypeExpr → Format
  | .previouslyDefined id => id
  | .integerSubrange lo hi => exprFmt lo ++ " .. " ++ exprFmt hi
  | .enum ids => "enum {" ++ sep ", " (ids.map .text) ++ "}"
  | .record decls => "record" ++ block (decls.map declFmt) ++ br ++ "end"
  | .array index elem => "array [" ++ typeExprFmt index ++ "] of " ++ typeExprFmt elem
  | .scalarset n => "scalarset(" ++ exprFmt n ++ ")"

/-- A declaration without its section keyword. -/
private partial def declFmt : Decl → Format
  | .const id e => id ++ " : " ++ exprFmt e
  | .type id t => id ++ " : " ++ typeExprFmt t
  | .var ids t => sep ", " (ids.map .text) ++ " : " ++ typeExprFmt t

/-- An expression in a context that requires precedence `prec`. -/
private partial def exprFmt (e : Expr) (prec : Nat := 0) : Format :=
  let parenIf (p : Nat) (f : Format) : Format := if p < prec then "(" ++ f ++ ")" else f
  match e with
  | .designator d => designatorFmt d
  | .integerConst i =>
    if i < 0 then exprFmt (.unaryMinus (.integerConst (-i))) prec else toString i
  | .call id args => id ++ "(" ++ sep ", " (args.map (exprFmt ·)) ++ ")"
  | .universal q body => "forall " ++ quantifierFmt q ++ " do " ++ exprFmt body ++ " end"
  | .existential q body => "exists " ++ quantifierFmt q ++ " do " ++ exprFmt body ++ " end"
  | .binop op lhs rhs =>
    let (p, lp, rp) := binopPrec op
    parenIf p (exprFmt lhs lp ++ s!" {op} " ++ exprFmt rhs rp)
  | .negation e => parenIf 50 ("!" ++ exprFmt e 50)
  | .unaryMinus e =>
    let f := exprFmt e 81
    -- `--` would start a comment.
    if f.pretty.startsWith "-" then "-(" ++ f ++ ")" else "-" ++ f
  | .conditional c t f =>
    parenIf 10 (exprFmt c 11 ++ " ? " ++ exprFmt t ++ " : " ++ exprFmt f 11)

private partial def designatorFmt : Designator → Format
  | .mk id sels => .join (.text id :: sels.map fun
    | .inl field => "." ++ field
    | .inr index => "[" ++ exprFmt index ++ "]")

private partial def quantifierFmt : Quantifier → Format
  | .simple id t => id ++ " : " ++ typeExprFmt t
  | .assign id lo hi step =>
    id ++ " := " ++ exprFmt lo ++ " to " ++ exprFmt hi
      ++ (match step with | none => .nil | some s => " by " ++ exprFmt s)
end

private def formalFmt : Formal → Format
  | .mk var ids t => (if var then "var " else "") ++ sep ", " (ids.map .text) ++ " : " ++ typeExprFmt t

private def aliasFmt : Alias → Format
  | .mk id e => id ++ " : " ++ exprFmt e

private def sectionKeyword : Decl → String
  | .const .. => "const"
  | .type .. => "type"
  | .var .. => "var"

/-- Declaration sections, one for each run of declarations of the same kind. -/
private def declSections (decls : List Decl) : List Format :=
  (decls.splitBy (sectionKeyword · == sectionKeyword ·)).map fun
    | [] => .nil
    | d :: ds => sectionKeyword d ++ block ((d :: ds).map declFmt)

private partial def statementFmt : Statement → Format
  | .assignment d e => designatorFmt d ++ " := " ++ exprFmt e
  | .ifstmt c thens elsifs elses =>
    "if " ++ exprFmt c ++ " then" ++ block (thens.map statementFmt)
      ++ .join (elsifs.map fun (c, ss) =>
        br ++ "elsif " ++ exprFmt c ++ " then" ++ block (ss.map statementFmt))
      ++ (if elses.isEmpty then .nil else br ++ "else" ++ block (elses.map statementFmt))
      ++ br ++ "end"
  | .switchstmt e cases elses =>
    "switch " ++ exprFmt e
      ++ .join (cases.map fun (es, ss) =>
        br ++ "case " ++ sep ", " (es.map (exprFmt ·)) ++ ":" ++ block (ss.map statementFmt))
      ++ (if elses.isEmpty then .nil else br ++ "else" ++ block (elses.map statementFmt))
      ++ br ++ "end"
  | .forstmt q ss => "for " ++ quantifierFmt q ++ " do" ++ block (ss.map statementFmt) ++ br ++ "end"
  | .whilestmt c ss => "while " ++ exprFmt c ++ " do" ++ block (ss.map statementFmt) ++ br ++ "end"
  | .aliasstmt as ss =>
    "alias " ++ sep "; " (as.map aliasFmt) ++ " do" ++ block (ss.map statementFmt) ++ br ++ "end"
  | .proccall id args => id ++ "(" ++ sep ", " (args.map (exprFmt ·)) ++ ")"
  | .clearstmt d => "clear " ++ designatorFmt d
  | .errorstmt msg => "error " ++ msg.quote
  | .assertstmt e msg => "assert " ++ exprFmt e ++ (if msg.isEmpty then "" else " " ++ msg.quote)
  | .assume e msg => "assume " ++ (if msg.isEmpty then "" else msg.quote ++ " ") ++ exprFmt e
  | .cover e msg => "cover " ++ (if msg.isEmpty then "" else msg.quote ++ " ") ++ exprFmt e
  | .putstmtexp e => "put " ++ exprFmt e
  | .putstmtstr s => "put " ++ s.quote
  | .returnstmt none => "return"
  | .returnstmt (some e) => "return " ++ exprFmt e
  | .undefine id => "undefine " ++ id

/-- Local declarations, if any, and the statements of a body. -/
private def bodyFmt (decls : List Decl) (stmts : List Statement) : Format :=
  .join ((declSections decls).map (br ++ ·))
    ++ br ++ "begin" ++ block (stmts.map statementFmt) ++ br ++ "end"

private def procDeclFmt : ProcDecl → Format
  | .procedure id formals decls stmts =>
    "procedure " ++ id ++ "(" ++ sep "; " (formals.map formalFmt) ++ ");" ++ bodyFmt decls stmts
  | .function id formals t decls stmts =>
    "function " ++ id ++ "(" ++ sep "; " (formals.map formalFmt) ++ ") : " ++ typeExprFmt t ++ ";"
      ++ bodyFmt decls stmts

private def nameFmt : Option String → Format
  | none => .nil
  | some name => " " ++ name.quote

private partial def ruleFmt : Rule → Format
  | .simplerule name guard decls stmts =>
    "rule" ++ nameFmt name
      ++ (match guard with | none => .nil | some e => " " ++ exprFmt e ++ " ==>")
      ++ bodyFmt decls stmts
  | .startstate name decls stmts => "startstate" ++ nameFmt name ++ bodyFmt decls stmts
  | .invariant name e => "invariant" ++ nameFmt name ++ " " ++ exprFmt e
  | .assumption name e => "assume" ++ nameFmt name ++ " " ++ exprFmt e
  | .cover name e => "cover" ++ nameFmt name ++ " " ++ exprFmt e
  | .liveness name e => "liveness" ++ nameFmt name ++ " " ++ exprFmt e
  | .ruleset qs rules =>
    "ruleset " ++ sep "; " (qs.map quantifierFmt) ++ " do" ++ block (rules.map ruleFmt) ++ br ++ "end"
  | .aliasrule as rules =>
    "alias " ++ sep "; " (as.map aliasFmt) ++ " do" ++ block (rules.map ruleFmt) ++ br ++ "end"

private def programFmt (p : Program) : Format :=
  let items := declSections p.decls ++ p.procdecls.map (procDeclFmt · ++ ";")
    ++ p.rules.map (ruleFmt · ++ ";")
  sep "\n\n" items ++ br

def TypeExpr.format : TypeExpr → Format := typeExprFmt
def Decl.format : Decl → Format := declFmt
def Expr.format (e : Expr) : Format := exprFmt e
def Designator.format : Designator → Format := designatorFmt
def Quantifier.format : Quantifier → Format := quantifierFmt
def Formal.format : Formal → Format := formalFmt
def Alias.format : Alias → Format := aliasFmt
def Statement.format : Statement → Format := statementFmt
def ProcDecl.format : ProcDecl → Format := procDeclFmt
def Rule.format : Rule → Format := ruleFmt
def Program.format : Program → Format := programFmt

instance : Std.ToFormat TypeExpr := ⟨TypeExpr.format⟩
instance : Std.ToFormat Decl := ⟨Decl.format⟩
instance : Std.ToFormat Expr := ⟨Expr.format⟩
instance : Std.ToFormat Designator := ⟨Designator.format⟩
instance : Std.ToFormat Quantifier := ⟨Quantifier.format⟩
instance : Std.ToFormat Formal := ⟨Formal.format⟩
instance : Std.ToFormat Alias := ⟨Alias.format⟩
instance : Std.ToFormat Statement := ⟨Statement.format⟩
instance : Std.ToFormat ProcDecl := ⟨ProcDecl.format⟩
instance : Std.ToFormat Rule := ⟨Rule.format⟩
instance : Std.ToFormat Program := ⟨Program.format⟩

instance : Repr TypeExpr := ⟨fun x _ => x.format⟩
instance : Repr Decl := ⟨fun x _ => x.format⟩
instance : Repr Expr := ⟨fun x _ => x.format⟩
instance : Repr Designator := ⟨fun x _ => x.format⟩
instance : Repr Quantifier := ⟨fun x _ => x.format⟩
instance : Repr Formal := ⟨fun x _ => x.format⟩
instance : Repr Alias := ⟨fun x _ => x.format⟩
instance : Repr Statement := ⟨fun x _ => x.format⟩
instance : Repr ProcDecl := ⟨fun x _ => x.format⟩
instance : Repr Rule := ⟨fun x _ => x.format⟩
instance : Repr Program := ⟨fun x _ => x.format⟩

instance : ToString TypeExpr := ⟨(·.format.pretty)⟩
instance : ToString Decl := ⟨(·.format.pretty)⟩
instance : ToString Expr := ⟨(·.format.pretty)⟩
instance : ToString Designator := ⟨(·.format.pretty)⟩
instance : ToString Quantifier := ⟨(·.format.pretty)⟩
instance : ToString Formal := ⟨(·.format.pretty)⟩
instance : ToString Alias := ⟨(·.format.pretty)⟩
instance : ToString Statement := ⟨(·.format.pretty)⟩
instance : ToString ProcDecl := ⟨(·.format.pretty)⟩
instance : ToString Rule := ⟨(·.format.pretty)⟩
instance : ToString Program := ⟨(·.format.pretty)⟩

end Murphi
