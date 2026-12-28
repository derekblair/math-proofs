import MathProofs.Erdos151.RamseyWalkBalance
import MathProofs.Erdos151.RamseyRare83

/-! At 126 edges five low vertices already preclude a tight six.
Each tight six would have two tight neighbors. Their continuations
would give different middle vertices in the walk of Section 595. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {x : Point}

private theorem two_tight (h : Thin A univ 8) (m : mass A univ = 252)
    (many : 5 ≤ (low A).card) (i : tight A x) :
    1 < ((neighborsIn A univ x).filter (tight A)).card := by
  have sub : sixes A ⊆ low A := fun _ j => mem_low.mpr (mem_sixes.mp j).le
  have := card_le_card sub
  have := counts h m
  have pay := paid_walk h i.1 i.2
  have := h.mass_split (mem_univ x)
  have := around h x
  obtain ⟨d,cut⟩ := i
  let k := if (sevens A).card = 10 then 2 else 3
  have each (y) (_ : y ∈ neighborsIn A univ x) :
      loss A y ≤ 2*(if tight A y then 1 else 0) + (if y ∈ sevens A then 1 else 0) +
        k * bonus A y := by
    have lo : 8 ≤ (neighborsIn A univ y).card + k := by
      have := min_five h y
      unfold k
      split
      · have eq : sixes A = low A := eq_of_subset_of_card_le sub (by omega)
        by_contra! bad
        have j : y ∈ low A := mem_low.mpr (by omega)
        rw [← eq,mem_sixes] at j
        omega
      omega
    have t : tight A y → (neighborsIn A univ y).card = 6 := fun j => j.1
    simp only [loss,bonus,mem_sevens]
    split_ifs <;> simp only [mul_zero,mul_one] <;> omega
  have bound := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← card_filter,restrict_count,← mul_sum] at bound
  unfold k at bound
  split at bound <;> omega

theorem no_tight (h : Thin A univ 8) (m : mass A univ = 252)
    (many : 5 ≤ (low A).card) (x : Point) : ¬ tight A x := by
  intro i
  obtain ⟨a,u,b,v,ne⟩ := one_lt_card.mp (two_tight h m many i)
  have extend (y) (j : y ∈ (neighborsIn A univ x).filter (tight A)) :
      ∃ z, tight A z ∧ z ≠ x ∧ y ∈ label A univ x z := by
    obtain ⟨z,p,q⟩ := exists_mem_ne (two_tight h m many (mem_filter.mp j).2) x
    exact ⟨z,(mem_filter.mp p).2,q,mem_label.mpr ⟨mem_univ _,
      (mem_neighbors.mp (mem_filter.mp j).1).2,
      (mem_neighbors.mp (mem_filter.mp p).1).2.symm⟩⟩
  obtain ⟨z,t,r,l⟩ := extend a u
  obtain ⟨w,s,q,k⟩ := extend b v
  exact ne (h.unique_walk83 (by simp) (mem_univ _) (mem_univ _) (mem_univ _)
    i.1 t.1 s.1 i.2 r.symm q.symm l k).2

theorem five_or_six (h : Thin A univ 8) (m : mass A univ = 252)
    (many : 5 ≤ (low A).card) :
    (∀ y, 6 ≤ (neighborsIn A univ y).card) ∧
    ((sixes A).card = 5 ∧ (sevens A).card = 10 ∨ Balance A) := by
  have sub : sixes A ⊆ low A := fun _ j => mem_low.mpr (mem_sixes.mp j).le
  have := card_le_card sub
  have := counts h m
  have total := sum_le_sum (demand h m (no_tight h m many))
  rw [charge] at total
  have := supply h m
  have eq : sixes A = low A := eq_of_subset_of_card_le sub (by omega)
  refine ⟨?_,?_⟩
  · intro y
    by_contra! bad
    have i : y ∈ low A := mem_low.mpr bad.le
    rw [← eq,mem_sixes] at i
    omega
  by_cases big : 6 ≤ (low A).card
  · exact .inr (balance h m big)
  exact .inl ⟨by omega,by omega⟩

end Erdos151.MarkSums.WalkDeficit
