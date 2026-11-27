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
