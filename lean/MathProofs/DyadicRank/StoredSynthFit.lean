import MathProofs.DyadicRank.StoredSynthGenerate

/-! A sufficient test using the number of distinct two-step
walks. The pair compiler fits at the original length allowance,
without increasing its coefficient. -/
namespace DyadicRank.StoredSynth
open StoredCut (multiplier)
open Sieve.Pinned (coefficient walks circuit_degree)
variable {n p Q : ℕ} {N : Fin n → List (Fin n)}

theorem mult_pos (p : ℕ) : 1 ≤ multiplier p := by
  cases p with
  | zero => exact le_rfl
  | succ j => rw [multiplier]; omega

theorem pair_factor (p d : ℕ) :
    Tape.Formula.factor p d ≤ 2^p*(d+2)*multiplier p := by
  induction p generalizing d with
  | zero => simp only [Tape.Formula.factor,pow_zero,multiplier,one_mul,mul_one]; omega
  | succ j ih =>
    let u := 2^j*(d+2)
    have hu : d+2 ≤ u := Nat.le_mul_of_pos_left _ (show 0 < 2^j from Nat.one_le_two_pow)
    have ha : Tape.Formula.factor j d ≤ u*multiplier j := ih d
    have hb : Tape.Formula.factor j (d+d+1) ≤ 2*u*multiplier j := by
      refine (ih _).trans (Nat.mul_le_mul_right _ ?_)
      calc
        _ ≤ 2^j*(2*(d+2)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2*u := by unfold u; ring
    rw [Tape.Formula.factor,multiplier,show 2^(j+1)*(d+2) = 2*u by
      unfold u; rw [pow_succ]; ring]
    refine (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left ha _)
      (Nat.mul_le_mul_left j (Nat.succ_le_succ hb))) 5).trans ?_
    nlinarith [Nat.mul_le_mul_left j hu,Nat.zero_le (u*multiplier j)]

theorem pairs_fit (d p b : ℕ) : 1+2*coefficient p ≤ StoredFast.coefficient d p b := by
  have h : 12*2^p*10 ≤ StoredFast.factor d p b := by
    unfold StoredFast.factor
    refine le_trans ?_ (Nat.le_add_left _ _)
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega : 12 ≤ 2*d+12)
      (Nat.pow_le_pow_left (by omega : 2 ≤ d+2) p)) (by unfold StoredFast.rate; omega)
  have hp : 1 ≤ 2^p := Nat.one_le_two_pow
  have hf : 2*(2^p*(2+2))+14 ≤ StoredFast.factor d p b+1 := by omega
  have hx := Nat.mul_le_mul_right (multiplier p) hf
  rw [Nat.add_mul,Nat.mul_assoc] at hx
  have hm := Nat.mul_le_mul_left 14 (mult_pos p)
  have hk := pair_factor p 2
  unfold coefficient StoredFast.coefficient
  omega

theorem bypass (d b : ℕ) (hp : 0 < p) (hq : 1 ≤ Q) (hw : walks N ≤ Q) :
    (baseline N p).code.length ≤ Q*StoredFast.coefficient d p b := by
  rw [(baseline_spec N p).2.1]
  refine (circuit_degree N hp).trans ?_
  refine (Nat.add_le_add hq (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hw))).trans ?_
  exact (show Q+2*Q*coefficient p = Q*(1+2*coefficient p) by ring).le.trans
    (Nat.mul_le_mul_left Q (pairs_fit d p b))

end DyadicRank.StoredSynth
