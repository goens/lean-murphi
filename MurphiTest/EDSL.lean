import Murphi.Syntax.EDSL
import Murphi.Syntax.Typeclasses

open Murphi

def foo := "bar"
/-- info: [foo : baz] -/
#guard_msgs in #eval [murϕ| var foo : baz]
/-- info: [bar : baz] -/
#guard_msgs in #eval [murϕ| var £foo : baz]

def test := "hi"
-- #eval [murϕ| (£test)_13 ]
-- #check [murϕ_statements|
-- sq := Sta.core_[j].lsq_.sq_;
-- lq := Sta.core_[j].lsq_.lq_;
-- ]

/-- info: ld_entry.phys_addr := ld_entry.virt_addr -/
#guard_msgs in #eval [murϕ| ld_entry.phys_addr := ld_entry.virt_addr]
/-- info: bar.phys_addr := ld_entry.virt_addr -/
#guard_msgs in #eval [murϕ| £(foo).phys_addr := ld_entry.virt_addr]
/-- info: next_state.core_[j].lsq_.lq_.ld_entries[i] := ld_entry -/
#guard_msgs in #eval [murϕ| next_state.core_[j].lsq_.lq_.ld_entries[i] := ld_entry]
-- The fields after an index are separate selectors.
#guard [murϕ_designator| a[i].b.c] ==
  Designator.mk "a" [.inr (.designator (Designator.mk "i" [])), .inl "b", .inl "c"]

/--
info: [ruleset j : cores_t do
 end]
-/
#guard_msgs (whitespace := lax) in #eval [murϕ| ruleset j : cores_t do endruleset]
/--
info: [ruleset j : cores_t do
   rule "await_translation TO await_fwd_check" Sta.core_[j].lsq_.lq_.ld_entries[i].ld_state = await_translation ==>
   var
     next_state : STATE;
     ld_entry : LD_ENTRY_VALUES;
   begin
     next_state := Sta;
     ld_entry := Sta.core_[j].lsq_.lq_.ld_entries[i];
     ld_entry.phys_addr := ld_entry.virt_addr;
     ld_entry.ld_state := await_fwd_check;
     next_state.core_[j].lsq_.lq_.ld_entries[i] := ld_entry;
     Sta := next_state;
   end;
 end]
-/
#guard_msgs (whitespace := lax) in #eval [murϕ|
ruleset j : cores_t do
rule "await_translation TO await_fwd_check"
Sta.core_[j].lsq_.lq_.ld_entries[i].ld_state = await_translation
==>
-- decls
var next_state : STATE;
var ld_entry : LD_ENTRY_VALUES;
begin
next_state := Sta;
ld_entry := Sta.core_[j].lsq_.lq_.ld_entries[i];

--# "translate" the address
--#NOTE TODO: access tlb? not quite necessary for litmus tests
ld_entry.phys_addr := ld_entry.virt_addr;

ld_entry.ld_state := await_fwd_check;

next_state.core_[j].lsq_.lq_.ld_entries[i] := ld_entry;

Sta := next_state;
end;
endruleset

]

def somestmts := [murϕ| a := b; b := c; ]
def somestmts' := [murϕ| £somestmts; b := c; ]
def onestmt := [murϕ| b := c ]

/--
info: if true then
  a := b;
  b := c;
end
-/
#guard_msgs in #eval [murϕ| if (true) then
  £somestmts
  endif]
/--
info: alias mem : init_state.mem_ do
  for i : addr_idx_t do
    mem.arr[i] := 0;
  end;
end
-/
#guard_msgs in #eval [murϕ_statement|
  alias mem:init_state.mem_ do
    for i : addr_idx_t do
      mem.arr[i] := 0;
    end;
    --#mem.msg
  endalias
]

/-- info: undefine init_state -/
#guard_msgs in #eval [murϕ_statement| undefine init_state]
/--
info: [undefine init_state,
 alias mem : init_state.mem_ do
   for i : addr_idx_t do
     mem.arr[i] := 0;
   end;
 end]
-/
#guard_msgs in #eval [murϕ_statements|
  undefine init_state;
  alias mem:init_state.mem_ do
    for i : addr_idx_t do
      mem.arr[i] := 0;
    end;
    --#mem.msg
  endalias;
]

example : [murϕ_expr| a.b[1] + 2] = [murϕ_expr| a.b[1] + 2] := by decide
example : [murϕ_expr| a.b + 2] ≠ [murϕ_expr| a.b.c + 2] := by decide
example : [murϕ_expr| x + y] ≠ [murϕ_expr| x - y] := by decide
example : somestmts ≠ somestmts' := by decide
example : [murϕ_statement| for i : t do x := i; endfor] = [murϕ_statement| for i : t do x := i; endfor] := by decide
#guard [murϕ_type_expr| array [0..3] of boolean] != [murϕ_type_expr| array [0..4] of boolean]

-- The printer adds the parentheses that the precedences need, and only those.
#guard toString [murϕ_expr| a ? b : (c ? d : e)] == "a ? b : (c ? d : e)"
#guard toString [murϕ_expr| (a ? b : c) ? d : e] == "(a ? b : c) ? d : e"
#guard toString [murϕ_expr| x = (!y)] == "x = (!y)"
#guard toString [murϕ_expr| !(a & b) | c] == "!(a & b) | c"
#guard toString [murϕ_expr| a - (b - c)] == "a - (b - c)"
#guard toString [murϕ_expr| (a - b) - c] == "a - b - c"
#guard toString [murϕ_expr| (a -> b) -> c] == "(a -> b) -> c"
#guard toString [murϕ_expr| -a * b] == "-a * b"
#guard toString [murϕ_expr| -(a * b)] == "-(a * b)"
-- `--` would start a comment.
#guard toString [murϕ_expr| - -x] == "-(-x)"
#guard toString (Expr.integerConst (-1)) == toString [murϕ_expr| -1]

/-- error: the literal 010 is not supported: rumur reads it differently -/
#guard_msgs in
#check [murϕ_expr| 010]
