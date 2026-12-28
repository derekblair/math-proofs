import MathProofs.DyadicRank.MomentOrbitBound

/-! One transitive permutation forces every weight row to be
constant. Thus the middle roles use at most one representative. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Route Sieve Sieve.Pinned Finset
variable {n p M : ℕ} {N : Input n} {w : Rows n p} {e : Equiv.Perm (Fin n)}

def OneCycle (e : Equiv.Perm (Fin n)) : Prop :=
  ∀ x y, ∃ i : ℕ, (e : Fin n → Fin n)^[i] x = y

theorem cycle_heads (he : Preserves N w e) (hc : OneCycle e)
    (hw : ∀ j, small M (w j)) (hg : (profileGuard M w).1 = true) :
    (middleHeads M w).card ≤ 1 := by
  have h (i : Fin p) (x y : Fin n) : middleRow w i x = middleRow w i y := by
    obtain ⟨k,hk⟩ := hc x y
    exact (weight_iterate he (.inr i) x k).trans (congrArg (w (.inr i)) hk)
  refine card_le_one.mpr fun i hi j hj => ?_
  have ha : Cross (middleRow w i) (middleRow w j) := by
    intro x y
    rw [h i x y,h j x y]
  exact (mem_filter.mp hi).2.symm.trans ((leader_eq hw hg ha).trans (mem_filter.mp hj).2)

theorem orbitSize_three (he : Preserves N w e) (hc : OneCycle e)
    (hw : ∀ j, small M (w j)) : orbitSize N M w e ≤ 3 := by
  unfold orbitSize
  split
  · rename_i hg
    have hu := cycle_heads he hc hw ((pinGate_iff _ hw).mp hg).1
    have ht := (orbitTest_iff N w e).mpr he
    rw [orbitCap,orbitKey,ite_eq_left ht]
    exact (min_le_right _ _).trans
      (Nat.mul_le_mul (Nat.add_le_add_left hu 2) (fixedSites_one (f := e) hc))
  · exact Nat.zero_le _

end DyadicRank.Cache.Slots.Deferred.Direct
