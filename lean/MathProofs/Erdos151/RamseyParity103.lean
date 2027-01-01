import MathProofs.Erdos151.RamseyMass103

/-! A capped deficit count at 131 edges. The inequalities allow all degrees
at most five in one class. No minimum degree is needed for the parity step. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Parity103

abbrev Vertex := Fin 34
variable {A : SimpleGraph Vertex}

def loss (A : SimpleGraph Vertex) (x : Vertex) := 8 - (neighborsIn A univ x).card

def sixes (A : SimpleGraph Vertex) := univ.filter fun x => (neighborsIn A univ x).card = 6

def low (A : SimpleGraph Vertex) := univ.filter fun x => (neighborsIn A univ x).card ≤ 5

private theorem middle (A : SimpleGraph Vertex) (U T : Finset Vertex) (f : Vertex → ℕ) :
    (∑ x ∈ T, ∑ y ∈ neighborsIn A U x, f y) =
      ∑ y ∈ U, (neighborsIn A T y).card * f y := by
  simp only [neighborsIn,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp_rw [show ∀ x, A.Adj x y ↔ A.Adj y x from fun x => A.adj_comm x y]
  rw [← sum_filter,sum_const,smul_eq_mul]

/- It suffices to see one unit everywhere and two at each eight. -/
set_option maxHeartbeats 1800000 in
theorem degrees (h : Thin A univ 8) (m : mass A univ = 262)
    (need : ∀ x, 1 ≤ (∑ y ∈ neighborsIn A univ x, loss A y) ∧
      ((neighborsIn A univ x).card = 8 → 2 ≤ ∑ y ∈ neighborsIn A univ x, loss A y)) :
    (low A).card = 0 ∧ (sixes A).card ≤ 2 := by
  let T := univ.filter fun x => (neighborsIn A univ x).card < 8
  let w := fun y => min 2 (loss A y)
  let u := fun x => ∑ y ∈ neighborsIn A univ x, w y
  have size : T.card + 2*(low A).card + (sixes A).card ≤ 10 := by
    have line : ∀ d ≤ 8, (if d < 8 then 1 else 0) +
        2*(if d ≤ 5 then 1 else 0) + (if d = 6 then 1 else 0) + d ≤ 8 := by decide
    have t := sum_le_sum (s := univ) fun x i => line _ (h.deg i)
    simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul,
      card_univ,Fintype.card_fin] at t
    unfold mass at m
    unfold T low sixes
    omega
  have total : (∑ x, u x) + 11*(low A).card + 2*(sixes A).card ≤ 70 := by
    have line : ∀ d ≤ 8, d * min 2 (8-d) + 7*d + 11*(if d ≤ 5 then 1 else 0) +
        2*(if d = 6 then 1 else 0) ≤ 56 := by decide
    have t := sum_le_sum (s := univ) fun x i => line _ (h.deg i)
    simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul,
      card_univ,Fintype.card_fin] at t
    unfold mass at m
    unfold u
    rw [middle]
    unfold w loss low sixes
    omega
  have hit (x : Vertex) : 1 ≤ (neighborsIn A T x).card := by
    by_contra! small
    have zero (y) (i : y ∈ neighborsIn A univ x) : loss A y = 0 := by
      unfold loss
      by_contra ne
      have j : y ∈ T := mem_filter.mpr ⟨mem_univ _,by omega⟩
      have k : y ∈ neighborsIn A T x := mem_neighbors.mpr ⟨j,(mem_neighbors.mp i).2⟩
      have := card_pos.mpr (show (neighborsIn A T x).Nonempty from ⟨y,k⟩)
      omega
    have t := (need x).1
    rw [sum_congr rfl zero,sum_const_zero] at t
    omega
  have internal : T.card ≤ mass A T := by
    have t := sum_le_sum (s := T) fun x _ => hit x
    simpa only [sum_const,smul_eq_mul,mul_one,mass] using t
  have mem_sixes {x} : x ∈ sixes A ↔ (neighborsIn A univ x).card = 6 := by simp [sixes]
  have paid : mass A T + (sixes A).card ≤ ∑ x ∈ T, u x := by
    have each (y) (i : y ∈ T) :
        (neighborsIn A T y).card + (if y ∈ sixes A then 1 else 0) ≤
          (neighborsIn A T y).card * w y := by
      have low := (mem_filter.mp i).2
      have := hit y
      by_cases d : (neighborsIn A univ y).card = 6
      · rw [ite_eq_left (mem_sixes.mpr d),show w y = 2 by unfold w loss; omega]
        omega
      rw [ite_eq_right (fun j => d (mem_sixes.mp j)),add_zero]
      have pos : 1 ≤ w y := by unfold w loss; omega
      simpa only [mul_one] using Nat.mul_le_mul_left (neighborsIn A T y).card pos
    have sub : sixes A ⊆ T := fun y j =>
      mem_filter.mpr ⟨mem_univ _,by rw [mem_sixes.mp j]; decide⟩
    have t := sum_le_sum each
    rw [sum_add_distrib,← card_filter,filter_mem_eq_inter,inter_eq_right.mpr sub] at t
    unfold u
    rw [middle]
    exact t.trans (sum_le_sum_of_subset (subset_univ T))
  have high (x) (i : x ∈ univ \ T) : (neighborsIn A univ x).card = 8 := by
    have := h.deg (mem_univ x)
    have no := (mem_sdiff.mp i).2
    simp only [T,mem_filter,mem_univ,true_and] at no
    omega
  have two (x) (i : x ∈ univ \ T) : 2 ≤ u x := by
    by_cases big : ∃ y ∈ neighborsIn A univ x, 2 ≤ loss A y
    · obtain ⟨y,j,b⟩ := big
      have p := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) j
      rwa [show w y = 2 from min_eq_left b] at p
    push Not at big
    unfold u
    rw [sum_congr (s₁ := neighborsIn A univ x) rfl fun y j =>
      (show w y = loss A y from min_eq_right (big y j).le)]
    exact (need x).2 (high x i)
  have bank := sum_le_sum two
  rw [sum_const,smul_eq_mul] at bank
  have n := card_sdiff_add_card_eq_card (subset_univ T)
  rw [card_univ,Fintype.card_fin] at n
  have balance := sum_sdiff (f := u) (subset_univ T)
  obtain ⟨_,even⟩ := mass_even A T
  constructor <;> omega

/-- All labels satisfy the incidence bound using only the local degree budget. -/
theorem labels (none : (low A).card = 0) (few : (sixes A).card ≤ 2)
    (L : Vertex → Finset (Fin 6))
    (budget : ∀ x, (neighborsIn A univ x).card + max 1 (L x).card ≤ 9) :
    (∑ x, (L x).card) + 2*(Frozen.blank L).card + (Frozen.once L).card ≤ 70 := by
  have each (x : Vertex) (_ : x ∈ univ) :
      (L x).card + 2*(if (L x).card = 0 then 1 else 0) +
        (if (L x).card = 1 then 1 else 0) ≤
        2 + (if (neighborsIn A univ x).card = 6 then 1 else 0) := by
    have hi : 6 ≤ (neighborsIn A univ x).card := by
      by_contra! small
      have i : x ∈ low A := mem_filter.mpr ⟨mem_univ _,by omega⟩
      have := card_pos.mpr (show (low A).Nonempty from ⟨x,i⟩)
      omega
    have := budget x
    split_ifs <;> omega
  have t := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul,
    card_univ,Fintype.card_fin] at t
  have eq : Frozen.once L = univ.filter fun x => (L x).card = 1 := by
    ext x
    simp [Frozen.mem_once]
  have zero : Frozen.blank L = univ.filter fun x => (L x).card = 0 := by
    ext x
    simp [Frozen.blank]
  rw [eq, zero]
  unfold sixes at few
  omega

end Erdos151.Parity103
