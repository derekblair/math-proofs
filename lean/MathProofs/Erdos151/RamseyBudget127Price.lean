import MathProofs.Erdos151.RamseyBudget127Load

/-! Reverse the mixed product of weight and loss. The resulting
local cost at a six carrying two marks is independent of its
neighbors' weights. An extra unit of neighbor loss then saves three. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label}

private theorem reverse_product (A : SimpleGraph Point) (f g : Point → ℕ) :
    (∑ x, f x * ∑ y ∈ neighborsIn A univ x, g y) =
      ∑ x, g x * ∑ y ∈ neighborsIn A univ x, f y := by
  simp only [mul_sum]
  simp only [neighborsIn,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  exact sum_congr rfl fun y _ => by rw [A.adj_comm,mul_comm]

private theorem slope {a b u v : ℕ} (cap : a+b ≤ 4) (lo : u ≤ v) :
    a*v + b*v + 4*u ≤ 4*v + (a+b)*u := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le lo
  have := Nat.mul_le_mul_right n cap
  simp only [mul_add,add_mul] at this ⊢
  omega

private theorem price_table : ∀ i ≤ 3, ∀ d ≤ 8, 6 ≤ d → d+i ≤ 9 →
    let a := 2*extra i - (8-d)
    a + extra i ≤ 4 ∧
    108 + 4*(if d = 7 then 1 else 0) + 13*(if i = 3 then 1 else 0) +
      (a + extra i)*(11-d) ≤
      4*(11-d) + 20*extra i + 4*gain i d + (if d = 6 then 1 else 0) + 12*d :=
  by decide +kernel

private theorem price_row {i d u v : ℕ} (floor : 6 ≤ d) (ceil : d ≤ 8)
    (cap : d+i ≤ 9) (lo : 11-d ≤ u) (le : v ≤ u) :
    108 + 4*(if d = 7 then 1 else 0) + 13*(if i = 3 then 1 else 0) +
      2*(extra i*v) + extra i*u ≤
    (8-d)*v + 4*u + 20*extra i + 4*gain i d + (if d = 6 then 1 else 0) + 12*d := by
  obtain ⟨limit,price⟩ := price_table i (by omega) d ceil floor cap
  have := slope limit lo
  have := Nat.mul_le_mul_left (2*extra i - (8-d)) le
  have upper := Nat.mul_le_mul_right v
    (show 2*extra i ≤ (8-d) + (2*extra i - (8-d)) by omega)
  rw [mul_assoc,add_mul] at upper
  omega

set_option maxHeartbeats 800000 in
theorem mixed127 (h : Rows A L) (m : mass A univ = 254)
    (none : ∀ x, ¬ refund A x) (loose : ∀ x, ¬ tight A x) :
    2*weighted A (fun x => extra (L x).card) + 13*(triples L).card + 192 ≤
      20*(∑ x, extra (L x).card) + 4*gains A L + (sixes A).card := by
  have each (x) (i : x ∈ (univ : Finset Point)) :
      108 + 4*(if x ∈ sevens A then 1 else 0) + 13*(if x ∈ triples L then 1 else 0) +
        2*(extra (L x).card * ∑ y ∈ neighborsIn A univ x, extra (L y).card) +
        extra (L x).card * (∑ y ∈ neighborsIn A univ x, loss A y) ≤
      loss A x * (∑ y ∈ neighborsIn A univ x, extra (L y).card) +
        4*(∑ y ∈ neighborsIn A univ x, loss A y) + 20*extra (L x).card +
        4*gain (L x).card (neighborsIn A univ x).card + (if x ∈ sixes A then 1 else 0) +
        12*(neighborsIn A univ x).card := by
    have floor := no_fives127 h.thin m none x
    simp only [mem_sevens,mem_sixes,mem_triple]
    refine price_row floor (h.thin.deg i) (h.degree x) ?_ ?_
    · have need := demand127 h.thin m none x
      simp only [mem_sevens,mem_sixes] at need
      by_cases six : (neighborsIn A univ x).card = 6
      · have := around h.thin x
        have line := stronger_line h.thin x
        rw [show bonus A x = 1 by simp [bonus,six,loose]] at line
        omega
      split_ifs at need <;> omega
    apply sum_le_sum
    intro y _
    have := h.degree y
    unfold extra loss
    omega
  have total := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,← card_filter,filter_mem_eq_inter,univ_inter,
    sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  rw [reverse_product A (fun x => extra (L x).card) (loss A)] at total
  have := distribution127 h.thin m none
  have := supply127 h.thin m none
  unfold mass at m
  simp only [weighted,← mul_sum,gains]
  omega

end Erdos151.MarkSums.WalkDeficit
