import Murphi.Syntax.Import
import Murphi.Check.Explore

open Murphi

/-! ## Expressions -/

def evalClosed (e : Expr) : Except Err Value := (⟦e⟧ {}).run #[]

-- The denotation reduces by `rfl` (the definitions are structurally recursive).
example : evalClosed [murϕ_expr| 1 + 2 * 3] = .ok (.int 7) := rfl
example : evalClosed [murϕ_expr| (0 - 7) / 2] = .ok (.int (-3)) := rfl
example : evalClosed [murϕ_expr| -(1 + 1) * 3 + 1] = .ok (.int (-5)) := rfl
example : evalClosed [murϕ_expr| forall i : 0..3 do (i * i) <= 9 endforall] = .ok (.bool true) := rfl
example : evalClosed [murϕ_expr| exists i : 0..3 do (i * i) = 5 endexists] = .ok (.bool false) := rfl
example : evalClosed [murϕ_expr| 1 / 0] = .error (.runtime .divisionByZero) := rfl
-- `&` stops early: the division by zero is never evaluated.
example : evalClosed [murϕ_expr| false & ((1 / 0) = 1)] = .ok (.bool false) := rfl

/-! ## Programs

The programs are in `tests/rumur`, where `run.sh` checks rumur's results. -/

murphi_file counter "../tests/rumur/counter.m"
murphi_file counterOverflow "../tests/rumur/counter-overflow.m"
murphi_file mutex "../tests/rumur/mutex.m"
murphi_file mutexBroken "../tests/rumur/mutex-broken.m"
murphi_file undefinedRead "../tests/rumur/undefined-read.m"
murphi_file recursion "../tests/rumur/recursion.m"
murphi_file whileLoop "../tests/rumur/while-loop.m"
murphi_file aliasReference "../tests/rumur/alias-reference.m"

#guard counter.check matches .ok 4
#guard counterOverflow.check matches .error (.action "inc" (.runtime (.outOfRange 4 0 3))) _
#guard mutex.check matches .ok 8
#guard mutexBroken.check matches .error (.invariant "mutex" none) _
#guard undefinedRead.check matches .error (.action "copy" (.runtime .undefinedRead)) _
#guard recursion.check (deadlock := false) matches .ok 1
#guard recursion.check matches .error .deadlock _
#guard whileLoop.check (deadlock := false) matches .ok 1
#guard aliasReference.check (deadlock := false) matches .ok 6

-- Bounds that rumur does not have.
#guard recursion.check (cfg := { depth := 3 }) matches .error (.startstate _ .outOfFuel) _
#guard whileLoop.check (cfg := { loopFuel := 5 }) matches .error (.startstate _ .outOfFuel) _
