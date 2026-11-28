/-!
Generic definitions that are neither in core/Std nor in Batteries, and could be
upstreamed there.
-/

namespace List

/-- Replace the value of the first entry with key `k`; the list is unchanged if
there is no such entry. The counterpart of `List.lookup`. -/
def replaceLookup [BEq α] (k : α) (v : β) : List (α × β) → List (α × β)
  | [] => []
  | (a, b) :: es => if k == a then (a, v) :: es else (a, b) :: replaceLookup k v es

end List

namespace Except

theorem bind_eq_ok {x : Except ε α} {f : α → Except ε β} {b : β} :
    x >>= f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem map_eq_ok {f : α → β} {x : Except ε α} {b : β} :
    f <$> x = .ok b ↔ ∃ a, x = .ok a ∧ f a = b := by
  cases x <;> simp [Functor.map, Except.map]

theorem pure_eq_ok {a b : α} : (pure a : Except ε α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

end Except
