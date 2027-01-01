import MathProofs.Erdos151.RamseyParity103

/-! At 131 edges no floor at degrees four or five is necessary.
The only possible low vertex would force an odd matching on the sevens. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Parity104
open Parity103

abbrev V := Fin 34
variable {A : SimpleGraph V}

def deg (A : SimpleGraph V) (x : V) := (neighborsIn A univ x).card

def load (A : SimpleGraph V) (x : V) := ∑ y ∈ neighborsIn A univ x, loss A y

theorem split (h : Thin A univ 8) (x : V) :
    mass A (dual A univ x) + 16 * deg A x = mass A univ + 2 * load A x := by
  have total : load A x + rowsum A univ x = deg A x * 8 := by
    unfold load rowsum loss deg
    rw [← sum_add_distrib]
    have eq (y) (_ : y ∈ neighborsIn A univ x) :
        8 - (neighborsIn A univ y).card + (neighborsIn A univ y).card = 8 := by
      have := h.deg (mem_univ y)
      omega
    rw [sum_congr rfl eq,sum_const,smul_eq_mul]
  have := h.mass_split (mem_univ x)
  omega

theorem count (A : SimpleGraph V) (w : V → ℕ) :
    (∑ x, ∑ y ∈ neighborsIn A univ x, w y) = ∑ y, deg A y * w y := by
  simp only [deg,neighborsIn,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp_rw [show ∀ x, A.Adj x y ↔ A.Adj y x from fun x => A.adj_comm x y]
  rw [← sum_filter,sum_const,smul_eq_mul]

set_option maxHeartbeats 2000000 in
theorem no_low (h : Thin A univ 8) (m : mass A univ = 262)
    (need : ∀ x, (6 ≤ deg A x → 1 ≤ load A x) ∧ (deg A x = 8 → 2 ≤ load A x)) :
    (low A).card = 0 := by
  let w := fun y => min 2 (loss A y)
  let u := fun x => ∑ y ∈ neighborsIn A univ x, w y
  let fee := fun x => (if deg A x ≤ 5 then 1 else 0) + (if deg A x = 6 then 1 else 0)
  have total : (∑ x, u x) + 11*(low A).card + 2*(sixes A).card ≤ 70 := by
    have line : ∀ d ≤ 8, d * min 2 (8-d) + 7*d + 11*(if d ≤ 5 then 1 else 0) +
        2*(if d = 6 then 1 else 0) ≤ 56 := by decide
    have t := sum_le_sum (s := univ) fun x i => line _ (h.deg i)
    simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul,
      card_univ,Fintype.card_fin] at t
    unfold u
    rw [count]
    change (∑ x, deg A x * w x) + 7*mass A univ + 11*(low A).card +
      2*(sixes A).card ≤ 34*56 at t
    omega
  have lower (x : V) (_ : x ∈ univ) : deg A x + fee x ≤ u x + 6 := by
    have top : deg A x ≤ 8 := h.deg (mem_univ x)
    have cap : 2 ≤ u x ∨ u x = load A x := by
      by_cases big : ∃ y ∈ neighborsIn A univ x, 2 ≤ loss A y
      · obtain ⟨y,j,b⟩ := big
        exact .inl ((min_eq_left b).ge.trans (single_le_sum (f := w) (fun _ _ => Nat.zero_le _) j))
      push Not at big
      exact .inr (sum_congr rfl fun y j => min_eq_right (big y j).le)
    have := need x
    unfold fee
    split_ifs <;> omega
  have fees : ∑ x, fee x = (low A).card + (sixes A).card := by
    unfold fee deg low sixes
    rw [sum_add_distrib,← card_filter,← card_filter]
  have all := sum_le_sum lower
  have sumD : ∑ x, deg A x = 262 := m
  rw [sum_add_distrib,sumD,fees,sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at all
  by_contra nonempty
  have exactLoad (x : V) : deg A x + fee x = u x + 6 := by
    by_contra diff
    have strict := sum_lt_sum lower ⟨x,mem_univ _,lt_of_le_of_ne (lower x (mem_univ _)) diff⟩
    rw [sum_add_distrib,sumD,fees,sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
      at strict
    omega
  let T := univ.filter fun x => deg A x = 7
  have size : T.card = 7 := by
    have each (x : V) (i : x ∈ univ) :
        deg A x + 3*(if deg A x ≤ 5 then 1 else 0) + 2*(if deg A x = 6 then 1 else 0) +
          (if deg A x = 7 then 1 else 0) = 8 := by
      have hi : deg A x ≤ 8 := h.deg i
      have enough := exactLoad x
      unfold fee at enough
      split_ifs at * <;> omega
    have t := sum_congr (s₁ := univ) rfl each
    simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul,
      card_univ,Fintype.card_fin,sumD] at t
    change 262 + 3*(low A).card + 2*(sixes A).card + T.card = 34*8 at t
    omega
  have mate (x : V) (i : x ∈ T) : (neighborsIn A T x).card = 1 := by
    have one : u x = 1 := by
      have := exactLoad x
      have d := (mem_filter.mp i).2
      unfold fee at this
      split_ifs at this <;> omega
    have eq (y : V) (j : y ∈ neighborsIn A univ x) :
        w y = if deg A y = 7 then 1 else 0 := by
      have le : w y ≤ u x := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) j
      have hi : deg A y ≤ 8 := h.deg (mem_univ y)
      change min 2 (8 - deg A y) ≤ u x at le
      change min 2 (8 - deg A y) = _
      split <;> omega
    unfold u at one
    rw [sum_congr rfl eq,← card_filter] at one
    simpa only [T,neighborsIn,filter_filter,and_comm] using one
  have inside := sum_congr (s₁ := T) rfl mate
  rw [sum_const,smul_eq_mul,size] at inside
  obtain ⟨_,even⟩ := mass_even A T
  unfold mass at even
  omega

theorem degrees (h : Thin A univ 8) (m : mass A univ = 262)
    (six : CutFloor103.At A 6 168) (seven : CutFloor103.At A 7 152)
    (eight : CutFloor103.At A 8 138) :
    (low A).card = 0 ∧ (sixes A).card ≤ 2 := by
  have need (x : V) : (6 ≤ deg A x → 1 ≤ load A x) ∧ (deg A x = 8 → 2 ≤ load A x) := by
    have top : deg A x ≤ 8 := h.deg (mem_univ x)
    have := split h x
    have f : deg A x = 6 → 168 ≤ mass A (dual A univ x) := six x
    have g : deg A x = 7 → 152 ≤ mass A (dual A univ x) := seven x
    have k : deg A x = 8 → 138 ≤ mass A (dual A univ x) := eight x
    omega
  have none := no_low h m need
  apply Parity103.degrees h m
  intro x
  refine ⟨(need x).1 ?_,(need x).2⟩
  by_contra! small
  have i : x ∈ low A := mem_filter.mpr ⟨mem_univ _,Nat.le_of_lt_succ small⟩
  exact (notMem_empty x) (card_eq_zero.mp none ▸ i)

end Erdos151.Parity104
