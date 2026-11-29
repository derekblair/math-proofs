import Mathlib

namespace C8OppositePairStocks

open Finset
open scoped BigOperators

/-- Both sides of a matching pair cannot have distinct outside neighbors.
If both sides are used, every spoke on them ends at the same single outside
vertex. The two-spoke option is available only when an admissible column
can contain both sides. -/
theorem pair_stock {U : Type*} [Fintype U]
    (L R : U → Prop) [DecidablePred L] [DecidablePred R]
    (l r cross : Nat) (hc : ∀ u, L u → R u → 2 ≤ cross)
    (lb : (univ.filter L).card ≤ l) (rb : (univ.filter R).card ≤ r)
    (opposite : ∀ x y, L x → R y → x = y) :
    (univ.filter L).card + (univ.filter R).card ≤ max l (max r cross) := by
  classical
  by_cases le : (univ.filter L).Nonempty
  · by_cases re : (univ.filter R).Nonempty
    · obtain ⟨x,hx⟩ := le
      obtain ⟨y,hy⟩ := re
      have lx := (mem_filter.mp hx).2
      have ry := (mem_filter.mp hy).2
      have eq := opposite x y lx ry
      subst y
      have a : (univ.filter L).card ≤ 1 := card_le_one.mpr (fun p hp q hq =>
        (opposite p x (mem_filter.mp hp).2 ry).trans
          (opposite q x (mem_filter.mp hq).2 ry).symm)
      have b : (univ.filter R).card ≤ 1 := card_le_one.mpr (fun p hp q hq =>
        (opposite x p lx (mem_filter.mp hp).2).symm.trans
          (opposite x q lx (mem_filter.mp hq).2))
      have h := hc x lx ry
      exact (show (univ.filter L).card + (univ.filter R).card ≤ cross by omega).trans
        ((le_max_right r cross).trans (le_max_right l (max r cross)))
    · have z : univ.filter R = ∅ := not_nonempty_iff_eq_empty.mp re
      simpa only [z,card_empty,Nat.add_zero] using lb.trans (le_max_left l (max r cross))
  · have z : univ.filter L = ∅ := not_nonempty_iff_eq_empty.mp le
    simpa only [z,card_empty,Nat.zero_add] using rb.trans
      ((le_max_left r cross).trans (le_max_right l (max r cross)))

theorem pair_total {I U : Type*} [Fintype I] [Fintype U]
    (T : I × Bool → U → Prop) [DecidableRel T]
    (room : I × Bool → Nat) (cross : I → Nat)
    (column : ∀ i u, T (i,false) u → T (i,true) u → 2 ≤ cross i)
    (row : ∀ p, (univ.filter (T p)).card ≤ room p)
    (opp : ∀ i x y, T (i,false) x → T (i,true) y → x = y) :
    (∑ p, (univ.filter (T p)).card) ≤
      ∑ i, max (room (i,false)) (max (room (i,true)) (cross i)) := by
  classical
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro i _
  rw [Fintype.sum_bool]
  simpa only [Nat.add_comm] using pair_stock (T (i,false)) (T (i,true))
    (room (i,false)) (room (i,true)) (cross i) (column i)
    (row (i,false)) (row (i,true)) (opp i)

#print axioms pair_stock
#print axioms pair_total
end C8OppositePairStocks
