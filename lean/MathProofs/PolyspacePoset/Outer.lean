import MathProofs.PolyspacePoset.Exact
import MathProofs.PolyspacePoset.Work
import Mathlib.Order.Preorder.Finite

/-! The first outer estimate. Each ideal is determined by its maximal
antichain. We sum the cost of all child traversals on one side of the cut,
at an arbitrary fixed size, so the same statement applies to the dual. -/

namespace PolyspacePoset

open Finset

variable {α : Type*} [DecidableEq α] [PartialOrder α] [DecidableLT α]
variable {P I J : Finset α} {M : List (α × α)} {d : ℕ}

omit [DecidableEq α] in
theorem Ideal.subset_of_maxima (hi : Ideal P I d) (hj : Ideal P J d)
    (he : maxima I ⊆ maxima J) : I ⊆ J := by
  intro x hx
  obtain ⟨y,le,hy⟩ := I.exists_le_maximal hx
  have m : y ∈ maxima I := mem_filter.mpr
    ⟨hy.1,fun z hz lt => lt.not_ge (hy.2 hz lt.le)⟩
  have yj := (mem_filter.mp (he m)).1
  rcases le.eq_or_lt with rfl|lt
  · exact yj
  · exact hj.down y yj x (hi.sub hx) lt

def antWeight (S : Finset α) : ℚ :=
  if ∀ x ∈ S, ∀ y ∈ S, ¬ x < y then (1/4 : ℚ)^S.card else 0

omit [DecidableEq α] in
theorem antWeight_nonneg (S : Finset α) : 0 ≤ antWeight S := by
  unfold antWeight
  split <;> positivity

private theorem ant_insert {x : α} (h : x ∉ I) :
    antWeight (insert x I) ≤ (1/4) * antWeight I := by
  unfold antWeight
  split
  next ha =>
    have a : ∀ y ∈ I, ∀ z ∈ I, ¬ y < z :=
      fun y hy z hz => ha y (mem_insert_of_mem hy) z (mem_insert_of_mem hz)
    rw [ite_eq_left a,card_insert_of_notMem h,pow_succ']
  next => exact mul_nonneg (by norm_num) (antWeight_nonneg I)

theorem unrestricted_ant (P : Finset α) :
    (∑ S ∈ P.powerset, antWeight S) ≤ (5/4 : ℚ)^P.card := by
  induction P using Finset.induction_on with
  | empty => simp [antWeight]
  | @insert x P hx ih =>
    rw [sum_powerset_insert hx, card_insert_of_notMem hx,pow_succ']
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (by norm_num))
    rw [← sum_add_distrib, mul_sum]
    exact sum_le_sum fun S hs => by linarith [ant_insert (notMem_mono (mem_powerset.mp hs) hx)]

theorem Matching.ant_total (hm : Matching P M) :
    (∑ S ∈ P.powerset, antWeight S) ≤
      (3/2 : ℚ)^M.length * (5/4 : ℚ)^(P.card - 2*M.length) := by
  induction M generalizing P with
  | nil => simpa using unrestricted_ant P
  | cons p m ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨hx,hy,lt,ht⟩ := hm
    let U := (P.erase x).erase y
    have xy := ne_of_lt lt
    have nx : x ∉ U := by simp [U]
    have ny : y ∉ U := by simp [U]
    have no : x ∉ insert y U := by simp [nx,xy]
    have e : insert x (insert y U) = P := by
      rw [show insert y U = P.erase x from insert_erase (mem_erase.mpr ⟨xy.symm,hy⟩),
        insert_erase hx]
    rw [← e,card_insert_of_notMem no,card_insert_of_notMem ny,List.length_cons,
      show U.card + 1 + 1 - 2*(m.length+1) = U.card - 2*m.length by omega,
      pow_succ', mul_assoc,sum_powerset_insert no,sum_powerset_insert ny,sum_powerset_insert ny]
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih ht) (by norm_num))
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun S hs => ?_
    have bad : antWeight (insert x (insert y S)) = 0 := by
      unfold antWeight
      exact ite_eq_right fun h => h x (mem_insert_self ..) y
        (mem_insert_of_mem (mem_insert_self ..)) lt
    linarith [ant_insert (notMem_mono (mem_powerset.mp hs) nx),
      ant_insert (notMem_mono (mem_powerset.mp hs) ny)]

def core (I : Finset α) := I \ maxima I

theorem core_balance (I : Finset α) : (core I).card + (maxima I).card = I.card :=
  card_sdiff_add_card_eq_card (filter_subset _ _)

def outerWork (xs : List α) (P : Finset α) (d : ℕ) : ℚ :=
  ∑ I ∈ ideals P d, (work xs (core I).card (core I) (maxima I) : ℚ)

variable {xs : List α}

theorem outer_by_antichains (hn : xs.Nodup) (hp : P ⊆ xs.toFinset) (d : ℕ) :
    outerWork xs P d ≤ overhead d * 4^d * ∑ S ∈ P.powerset, antWeight S := by
  rw [mul_sum]
  refine sum_le_sum_of_injOn maxima ?_ ?_ ?_ ?_
  · intro I hi J hj he
    have a := mem_ideals.mp hi
    have b := mem_ideals.mp hj
    exact Subset.antisymm (a.subset_of_maxima b he.le) (b.subset_of_maxima a he.ge)
  · intro S hs
    obtain ⟨I,hi,rfl⟩ := mem_image.mp hs
    exact mem_powerset.mpr ((filter_subset _ _).trans (mem_ideals.mp hi).sub)
  · intro I hi
    have h := mem_ideals.mp hi
    have sub : core I ⊆ xs.toFinset := sdiff_subset.trans (h.sub.trans hp)
    have empty : Matching (core I) [] := trivial
    have he := work_bound hn sub empty (core I).card (maxima I)
    have bal := (core_balance I).trans h.size
    have ha : antWeight (maxima I) = (1/4 : ℚ)^(maxima I).card :=
      by
        unfold antWeight
        apply ite_eq_left
        intro x hx y hy
        exact (mem_filter.mp hx).2 y (mem_filter.mp hy).1
    rw [ha]
    have val : (4 : ℚ)^d * (1/4 : ℚ)^(maxima I).card = 4^(core I).card := by
      rw [← bal,pow_add,mul_assoc,← mul_pow]
      norm_num
    rw [mul_assoc,val]
    apply he.trans
    simp only [potential,discount,List.length_nil,pow_zero,mul_one]
    exact mul_le_mul_of_nonneg_right (overhead_mono (by omega)) (by positivity)
  · exact fun S _ _ => mul_nonneg (by unfold overhead; positivity) (antWeight_nonneg S)

theorem outer_A (hn : xs.Nodup) (hp : P ⊆ xs.toFinset) (hm : Matching P M) (d : ℕ) :
    outerWork xs P d ≤ overhead d * 4^d *
      ((3/2 : ℚ)^M.length * (5/4 : ℚ)^(P.card - 2*M.length)) := by
  exact (outer_by_antichains hn hp d).trans
    (mul_le_mul_of_nonneg_left hm.ant_total (by unfold overhead; positivity))

end PolyspacePoset
