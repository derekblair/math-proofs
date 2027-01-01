import URMCanonKey
import URMKeyBitsTotal
import URMSearchCost

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon
open Assembly
open Routing (spanBits_eq)
variable {b n m : ℕ}

/-- The raw rows and the pairs of permutations each fit in a state
bound. Their product still fits in the attempt bound. -/
theorem shape_counts (hn : n ≤ 3*b) (hm : m ≤ 3*b) :
    Fintype.card (Row b n m) ≤ 2^attemptBits b ∧
    Fintype.card (Row b n m) * Fintype.card (Renaming n m) ≤ 2^attemptBits b := by
  have rowsLe : Fintype.card (Row b n m) ≤ states b := by
    unfold states
    exact (layer_bound hn hm).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have namesLe : Fintype.card (Renaming n m) ≤ states b := by
    rw [Renaming,Fintype.card_prod]
    apply (Nat.mul_le_mul (perm_bound hn) (perm_bound hm)).trans
    rw [← pow_add,states]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have pos : 1 ≤ branches b := (by decide : 1 ≤ 2).trans (two_branches b)
  exact ⟨rowsLe.trans (states_attempt_power b),
    (Nat.mul_le_mul rowsLe (namesLe.trans
      (le_mul_of_one_le_right (Nat.zero_le _) pos))).trans (attempts_power b)⟩

def factor (b : ℕ) :=
  let r := readPrice b (3*b) (3*b)
  r + (r + (trialPrice b (3*b) (3*b)+1) + 3*rowWidth b (3*b) (3*b))

theorem prices_le (hn : n ≤ 3*b) (hm : m ≤ 3*b) :
    readPrice b n m ≤ readPrice b (3*b) (3*b) ∧
    trialPrice b n m ≤ trialPrice b (3*b) (3*b) ∧
    rowWidth b n m ≤ rowWidth b (3*b) (3*b) := by
  have cap (u v : ℕ) (hu : u ≤ 3*b) (hv : v ≤ 3*b) :
      fieldWidth b u v = Nat.log 2 (7*b+1) + 1 := by
    rw [fieldWidth,max_eq_left (show b+u+v+1 ≤ 7*b+1 by omega)]
  simp only [readPrice,trialPrice,rowWidth,spanBits_eq,cap n m hn hm,cap (3*b) (3*b) le_rfl le_rfl]
  refine ⟨?_,?_,?_⟩ <;> gcongr <;> omega

theorem price_bound (hn : n ≤ 3*b) (hm : m ≤ 3*b) :
    price b n m ≤ factor b * 2^attemptBits b := by
  obtain ⟨rowsLe,both⟩ := shape_counts hn hm
  obtain ⟨readLe,testLe,widthLe⟩ := prices_le hn hm
  let q := 2^attemptBits b
  let r := readPrice b (3*b) (3*b)
  let t := trialPrice b (3*b) (3*b)
  let w := rowWidth b (3*b) (3*b)
  let h := Fintype.card (Row b n m)
  let p := Fintype.card (Renaming n m)
  calc
    _ = readPrice b n m + (h*readPrice b n m + h*p*(trialPrice b n m+1)
        + h*(3*rowWidth b n m)) := by unfold price candidatePrice h p; ring
    _ ≤ q*r + (q*r + q*(t+1) + q*(3*w)) := by
      refine Nat.add_le_add (readLe.trans (le_mul_of_one_le_left (Nat.zero_le _) ?_))
        (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul rowsLe readLe)
          (Nat.mul_le_mul both (Nat.add_le_add_right testLe 1)))
          (Nat.mul_le_mul rowsLe (Nat.mul_le_mul_left 3 widthLe)))
      unfold q
      exact Nat.succ_le_of_lt (by positivity)
    _ = _ := by unfold factor q r t w; ring

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.shape_counts
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.prices_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.price_bound
