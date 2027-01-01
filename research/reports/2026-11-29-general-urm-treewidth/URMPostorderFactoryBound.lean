import URMPostorderFactory
import URMPostorderEnvelope

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

theorem keyLimit_le_states_sq (b : ℕ) : keyLimit b ≤ (states b)^2 := by
  rw [keyLimit,states,← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem cutLimit_le_branches_sq (b : ℕ) : cutLimit b ≤ (branches b)^2 := by
  have h : 2^(7*b+1) ≤ branches b :=
    (Nat.pow_le_pow_left (show 2 ≤ 7*b+2 by omega) (7*b+1)).trans (Nat.le_add_right _ 1)
  rw [cutLimit,pow_two]
  exact Nat.mul_le_mul ((Nat.lt_two_pow_self (n := 7*b+1)).le.trans h) h

/-- The trial allowance depends only on the bag width. With
q = 2^attemptBits, each lookup costs at most 3q² trials and
there are at most 9q² kinds of instructions. -/
theorem factoryLimit_power (b : ℕ) : factoryLimit b ≤ 31 * (2^attemptBits b)^7 := by
  let q := 2^attemptBits b
  have pos : 0 < q := by unfold q; positivity
  have low : q ≤ q^2 := by
    rw [pow_two]
    exact le_mul_of_one_le_right (Nat.zero_le _) (Nat.succ_le_of_lt pos)
  have addr : 2^stateBits b ≤ q :=
    Nat.pow_le_pow_right (by decide) (show stateBits b ≤ attemptBits b by unfold attemptBits; omega)
  have slots : b ≤ q := by
    have h : b ≤ stateBits b := by
      unfold stateBits
      exact le_trans (by omega : b ≤ 15*b+2) (le_mul_of_one_le_left (Nat.zero_le _) (by omega))
    exact h.trans ((Nat.lt_two_pow_self (n := stateBits b)).le.trans addr)
  have br : branches b ≤ q := (branch_power b).trans
    (Nat.pow_le_pow_right (by decide) (show branchBits b ≤ attemptBits b by unfold attemptBits; omega))
  have key : keyLimit b ≤ q^2 :=
    (keyLimit_le_states_sq b).trans (Nat.pow_le_pow_left ((states_power b).trans addr) 2)
  have cut : cutLimit b ≤ q^2 :=
    (cutLimit_le_branches_sq b).trans (Nat.pow_le_pow_left br 2)
  have look : lookupLimit b ≤ 3*q^2 := by unfold lookupLimit; omega
  have kindsBound : kinds b ≤ 9*q^2 := by
    have pair : b*b ≤ q^2 := by rw [pow_two]; exact Nat.mul_le_mul slots slots
    rw [kinds,mul_assoc 4 b b]
    omega
  have row : rowLimit b ≤ q * (3*q^2) := Nat.mul_le_mul br look
  calc
    factoryLimit b ≤ q^2 + q*(3*q^2) + 9*q^2 * (q*(q*(q*(3*q^2)))) :=
      Nat.add_le_add (Nat.add_le_add key (Nat.mul_le_mul addr look))
        (Nat.mul_le_mul kindsBound (Nat.mul_le_mul addr (Nat.mul_le_mul addr row)))
    _ = q^2 + 3*q^3 + 27*q^7 := by ring
    _ ≤ 31*q^7 := by
      have h₂ := Nat.pow_le_pow_right pos (by decide : 2 ≤ 7)
      have h₃ := Nat.pow_le_pow_right pos (by decide : 3 ≤ 7)
      omega

/-- Embed the predicate-trial count in the same envelope as the
evaluator. A trial still requires a separate implementation cost. -/
theorem factoryLimit_le (b d w : ℕ) : factoryLimit b ≤ envelope b d w := by
  refine (factoryLimit_power b).trans ?_
  refine (Nat.mul_le_mul_right _ (show 31 ≤ 2^5 by decide)).trans ?_
  rw [← pow_mul,← pow_add]
  refine (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 5 + attemptBits b * 7 ≤ (attemptBits b + 4)*40 by omega)).trans ?_
  unfold envelope
  exact le_mul_of_one_le_right (Nat.zero_le _) (Nat.succ_le_of_lt (by positivity))

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.keyLimit_le_states_sq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.cutLimit_le_branches_sq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.factoryLimit_power
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.factoryLimit_le
