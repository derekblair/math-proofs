import Mathlib.Data.Finset.Card
namespace D19H15GhostStock

/-- Each adjacent pair has zero common old neighbors. Each nonadjacent
pair has at most two, before allowing for the internal middle vertex.
At equality all old cross degrees have size one or two. -/
theorem equality_counts (s nonempty overcount pairs cross : Nat)
    (hn : nonempty ≤ 9)
    (hp : pairs + 2 * s ≤ 6)
    (hc : cross + overcount ≤ nonempty + pairs)
    (H : 2 * s + cross = 15) :
    nonempty = 9 ∧ overcount = 0 ∧ pairs + 2 * s = 6 := by omega

/-- Once every double is saturated, matching it to a distinct single
leaves at most one old of degree one in either ghost anchor. -/
theorem no_two_degree_one (s doubles singles matched low : Nat)
    (anchor : s = 0 ∨ s = 1)
    (d : doubles + 2 * s = 6) (n : doubles + singles = 9)
    (inj : doubles ≤ matched) (disjoint : matched + low ≤ singles) :
    low ≤ 1 := by
  rcases anchor with h | h <;> omega

/-- A D-isolated ghost leaves a single pair to which the overlap bound
applies. A nonadjacent pair can share at most two olds; an adjacent pair
cannot share any. The old-degree stock also gives the lower bound. -/
theorem isolated_ghost_H11 (H old cross shared internal : Nat)
    (stock : H + old = 38) (om : old ≤ 27)
    (ghost : H = cross + 2 * internal)
    (cx : cross ≤ 9 + shared)
    (sh : shared + 2 * internal ≤ 2) : H = 11 := by omega

#print axioms isolated_ghost_H11
#print axioms equality_counts
#print axioms no_two_degree_one
end D19H15GhostStock
