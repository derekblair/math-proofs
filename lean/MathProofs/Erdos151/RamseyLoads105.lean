import MathProofs.Erdos151.RamseyParity104

/-! At 129 edges use only the floors at seven and eight. Two choices
of weight isolate all the sixes from one another and from the sevens. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Loads105
open Parity104 Parity103

variable {A : SimpleGraph V}

def sevens (A : SimpleGraph V) := univ.filter fun x => deg A x = 7

structure Demand (A : SimpleGraph V) : Prop where
  thin : Thin A univ 8
  size : mass A univ = 258
  need : ∀ x, 7 ≤ deg A x → 3 ≤ load A x

theorem demand (h : Thin A univ 8) (m : mass A univ = 258)
    (seven : CutFloor103.At A 7 152) (eight : CutFloor103.At A 8 136) : Demand A := by
  refine ⟨h,m,fun x i => ?_⟩
  have := Parity104.split h x
  have hi : deg A x ≤ 8 := h.deg (mem_univ x)
  have a : deg A x = 7 → 152 ≤ mass A (dual A univ x) := seven x
  have b : deg A x = 8 → 136 ≤ mass A (dual A univ x) := eight x
  omega

theorem Demand.supply (h : Demand A) :
    (∑ x, load A x) + 6*(low A).card + 2*(sixes A).card ≤ 98 := by
  have line : ∀ d ≤ 8, d*(8-d) + 7*d + 6*(if d ≤ 5 then 1 else 0) +
      2*(if d = 6 then 1 else 0) ≤ 56 := by decide
  have all := sum_le_sum (s := univ) fun x i => line _ (h.thin.deg i)
  simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul,
    card_univ,Fintype.card_fin] at all
  change (∑ x, deg A x * loss A x) + 7*mass A univ + 6*(low A).card +
    2*(sixes A).card ≤ 34*56 at all
  unfold load
  rw [Parity104.count]
  rw [h.size] at all
  omega

private theorem required (h : Demand A) (x : V) (_ : x ∈ univ) :
    3 ≤ load A x + 3*(if deg A x ≤ 5 then 1 else 0) + 3*(if deg A x = 6 then 1 else 0) := by
  have := h.need x
  split_ifs <;> omega

theorem Demand.range (h : Demand A) :
    4 ≤ (sixes A).card ∧ (∀ x, 6 ≤ deg A x) ∧
    2*(sixes A).card + (sevens A).card = 14 := by
  have line : ∀ d ≤ 8, d + 3*(if d ≤ 5 then 1 else 0) +
      2*(if d = 6 then 1 else 0) ≤ 8 := by decide
  have all := sum_le_sum (s := univ) fun x i => line _ (h.thin.deg i)
  have t := sum_le_sum (required h)
  simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul,
    card_univ,Fintype.card_fin] at all t
  change mass A univ + 3*(low A).card + 2*(sixes A).card ≤ 34*8 at all
  change 34*3 ≤ (∑ x, load A x) + 3*(low A).card + 3*(sixes A).card at t
  have := h.supply
  rw [h.size] at all
  have six (x) : 6 ≤ deg A x := by
    by_contra! small
    have i : x ∈ low A := mem_filter.mpr ⟨mem_univ _,Nat.le_of_lt_succ small⟩
    have := card_pos.mpr (show (low A).Nonempty from ⟨x,i⟩)
    omega
  refine ⟨by omega,six,?_⟩
  have eq (x : V) (i : x ∈ univ) :
      deg A x + 2*(if deg A x = 6 then 1 else 0) + (if deg A x = 7 then 1 else 0) = 8 := by
    have high : deg A x ≤ 8 := h.thin.deg i
    have := six x
    split_ifs <;> omega
  have q := sum_congr (s₁ := univ) rfl eq
  simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul,
    card_univ,Fintype.card_fin] at q
  change mass A univ + 2*(sixes A).card + (sevens A).card = 34*8 at q
  rw [h.size] at q
  omega

theorem Demand.tight (h : Demand A) (four : (sixes A).card = 4) (x : V) :
    load A x + 3*(if deg A x = 6 then 1 else 0) = 3 := by
  have := h.supply
  have le (z : V) (_ : z ∈ univ) :
      3 ≤ load A z + 3*(if deg A z = 6 then 1 else 0) := by
    have := h.need z
    have := h.range.2.1 z
    split <;> omega
  apply le_antisymm _ (le x (mem_univ x))
  by_contra! big
  have bad := sum_lt_sum le ⟨x,mem_univ _,big⟩
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,← mul_sum,← card_filter] at bad
  change 34*3 < (∑ x, load A x) + 3*(sixes A).card at bad
  omega

def weight (A : SimpleGraph V) (x : V) := if deg A x = 6 then 3 else if deg A x = 7 then 2 else 0

theorem Demand.clean (h : Demand A) : (sixes A).card ≤ 5 ∧
    ∀ x ∈ sixes A, ∀ y ∈ neighborsIn A univ x, deg A y = 8 := by
  obtain ⟨four,six,_⟩ := h.range
  let w (x) := ∑ y ∈ neighborsIn A univ x, weight A y
  have each (x : V) (i : x ∈ univ) :
      deg A x * weight A x + 14*deg A x + 10*(if deg A x = 6 then 1 else 0) = 112 := by
    have hi : deg A x ≤ 8 := h.thin.deg i
    exact (show ∀ d ≤ 8, 6 ≤ d →
      d * (if d = 6 then 3 else if d = 7 then 2 else 0) + 14*d +
        10*(if d = 6 then 1 else 0) = 112 by decide) _ hi (six x)
  have total : (∑ x, w x) + 10*(sixes A).card = 196 := by
    have eq := sum_congr (s₁ := univ) rfl each
    simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul,
      card_univ,Fintype.card_fin] at eq
    change (∑ x, deg A x * weight A x) + 14*mass A univ + 10*(sixes A).card = 34*112 at eq
    rw [h.size] at eq
    unfold w
    rw [Parity104.count]
    omega
  have line (x : V) (_ : x ∈ univ) : 5 ≤ w x + 5*(if deg A x = 6 then 1 else 0) := by
    have pair (y) (_ : y ∈ neighborsIn A univ x) : 3 * loss A y ≤ 2 * weight A y := by
      have := six y
      change 3*(8-deg A y) ≤ _
      unfold weight
      split_ifs <;> omega
    have t := sum_le_sum pair
    rw [← mul_sum,← mul_sum] at t
    change 3*load A x ≤ 2*w x at t
    have := h.need x
    have := six x
    split <;> omega
  have base := sum_le_sum line
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,← mul_sum,← card_filter] at base
  change 34*5 ≤ (∑ x, w x) + 5*(sixes A).card at base
  refine ⟨by omega,?_⟩
  intro x i y j
  by_contra ne
  have dx : deg A x = 6 := (mem_filter.mp i).2
  by_cases size : (sixes A).card = 4
  · have := h.tight size x
    rw [ite_eq_left dx] at this
    have le : loss A y ≤ load A x := single_le_sum (f := loss A) (fun _ _ => Nat.zero_le _) j
    change 8 - deg A y ≤ load A x at le
    have hi : deg A y ≤ 8 := h.thin.deg (mem_univ _)
    omega
  have sy : 2 ≤ w x := by
    apply le_trans _ (single_le_sum (f := weight A) (fun _ _ => Nat.zero_le _) j)
    have hi : deg A y ≤ 8 := h.thin.deg (mem_univ _)
    have := six y
    unfold weight
    split_ifs <;> omega
  have strong (z : V) (k : z ∈ univ) :
      5 + (if z = x then 2 else 0) ≤ w z + 5*(if deg A z = 6 then 1 else 0) := by
    by_cases e : z = x
    · subst z
      simp only [dx,ite_true]
      omega
    simpa only [ite_eq_right e,add_zero] using line z k
  have bad := sum_le_sum strong
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,
    sum_ite_eq' _ x,ite_eq_left (mem_univ x),sum_add_distrib,← mul_sum,← card_filter] at bad
  change 34*5+2 ≤ (∑ x, w x) + 5*(sixes A).card at bad
  omega

end Erdos151.Loads105
