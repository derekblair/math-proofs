import MathProofs.Erdos151.RamseyWalkDeficit

/-! If six vertices have degree at most six at 126 edges,
all six have degree six. Every local deficit bound is exact. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit
open Frozen TripleBlocks

variable {A : SimpleGraph Point}

def low (A : SimpleGraph Point) := univ.filter fun x => (neighborsIn A univ x).card ≤ 6

theorem mem_low {x : Point} : x ∈ low A ↔ (neighborsIn A univ x).card ≤ 6 := by simp [low]

structure Balance (A : SimpleGraph Point) : Prop where
  thin : Thin A univ 8
  six : (sixes A).card = 6
  seven : (sevens A).card = 8
  floor : ∀ x, 6 ≤ (neighborsIn A univ x).card
  exact_row : ∀ x, (neighborsIn A univ x).card + 2*(neighborsIn A (sixes A) x).card +
    (neighborsIn A (sevens A) x).card = 11 + (if x ∈ sixes A then 1 else 0)

private theorem demand (h : Thin A univ 8) (m : mass A univ = 252)
    (few : (sevens A).card ≤ 8) (x : Point) :
    11 + (if x ∈ low A then 1 else 0) ≤
      (neighborsIn A univ x).card + ∑ y ∈ neighborsIn A univ x, loss A y := by
  have := around h x
  have := deficit_line h x
  split
  next i =>
    have bound := mem_low.mp i
    have := min_five h x
    have eq := h.mass_split (mem_univ x)
    by_cases six : (neighborsIn A univ x).card = 6
    · have ne : mass A (dual A univ x) ≠ 166 := by
        intro cut
        have := sevens_needed h six cut
        omega
      omega
    have size : (dual A univ x).card = 28 := by
      have n := dual_size (G := A) (mem_univ x)
      rw [card_univ,Fintype.card_fin] at n
      omega
    have := (active_inputs (V := Point)).at28 (h.away (mem_univ x)) size
    omega
  omega

private theorem counts (h : Thin A univ 8) (m : mass A univ = 252) :
    3*(low A).card + (sevens A).card = 20 + (sixes A).card := by
  have eq (d : ℕ) (lo : 5 ≤ d) (hi : d ≤ 8) :
      3*(if d ≤ 6 then 1 else 0) + (if d = 7 then 1 else 0) + d =
        8 + (if d = 6 then 1 else 0) := by interval_cases d <;> decide
  have t := sum_congr (s₁ := univ) rfl fun x i => eq _ (min_five h x) (h.deg i)
  simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul,
    card_univ,Fintype.card_fin] at t
  unfold mass at m
  unfold low sixes sevens
  omega

private theorem supply (h : Thin A univ 8) (m : mass A univ = 252) :
    (∑ x, ((neighborsIn A univ x).card + ∑ y ∈ neighborsIn A univ x, loss A y)) +
      6*(low A).card = 392 + 4*(sixes A).card := by
  have eq (d : ℕ) (lo : 5 ≤ d) (hi : d ≤ 8) :
      d*(8-d) + 7*d + 6*(if d ≤ 6 then 1 else 0) =
        56 + 4*(if d = 6 then 1 else 0) := by interval_cases d <;> decide
  have t := sum_congr (s₁ := univ) rfl fun x i => eq _ (min_five h x) (h.deg i)
  simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul,
    card_univ,Fintype.card_fin] at t
  unfold mass at m
  rw [sum_add_distrib,TripleWalks.by_middle]
  unfold loss low sixes
  omega

private theorem restrict_count (S : Finset Point) (x : Point) :
    (∑ y ∈ neighborsIn A univ x, if y ∈ S then 1 else 0) = (neighborsIn A S x).card := by
  rw [← card_filter]
  congr 1
  ext y
  simp only [mem_filter,mem_neighbors,mem_univ,true_and,and_comm]

set_option maxHeartbeats 800000 in
theorem balance (h : Thin A univ 8) (m : mass A univ = 252)
    (many : 6 ≤ (low A).card) : Balance A := by
  have sub : sixes A ⊆ low A := fun _ i => mem_low.mpr (mem_sixes.mp i).le
  have := card_le_card sub
  have := counts h m
  have few : (sevens A).card ≤ 8 := by omega
  have each := fun (x : Point) (_ : x ∈ univ) => demand h m few x
  have total := sum_le_sum each
  have charge : (∑ x : Point, (11 + if x ∈ low A then 1 else 0)) = 374 + (low A).card := by
    rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,← card_filter,
      filter_mem_eq_inter,univ_inter]
  rw [charge] at total
  have := supply h m
  have eq : sixes A = low A := eq_of_subset_of_card_le sub (by omega)
  have lo (x) : 6 ≤ (neighborsIn A univ x).card := by
    by_contra! bad
    have i : x ∈ low A := mem_low.mpr bad.le
    rw [← eq,mem_sixes] at i
    omega
  refine ⟨h,by omega,by omega,lo,?_⟩
  intro x
  have exact_cost : 11 + (if x ∈ low A then 1 else 0) =
      (neighborsIn A univ x).card + ∑ y ∈ neighborsIn A univ x, loss A y := by
    by_contra ne
    have strict := sum_lt_sum each ⟨x,mem_univ _,lt_of_le_of_ne (each x (mem_univ _)) ne⟩
    rw [charge] at strict
    omega
  have per (y) (_ : y ∈ neighborsIn A univ x) :
      loss A y = 2*(if y ∈ sixes A then 1 else 0) + (if y ∈ sevens A then 1 else 0) := by
    have := lo y
    simp only [loss,mem_sixes,mem_sevens]
    split_ifs <;> omega
  rw [← eq,sum_congr rfl per,sum_add_distrib,← mul_sum,restrict_count,restrict_count] at exact_cost
  omega

end Erdos151.MarkSums.WalkDeficit
