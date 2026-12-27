import URMTableTape
import URMPartialBuckets

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
open KeyBits KeyBits.Canon
variable {b : ℕ}

/-- A position pays either for a continuation and a whole key or for
a single stop. Charge only the marker and both tags to control. -/
def transfers (b : ℕ) := 2 * (keyWidth b + 1)
def decisions (b : ℕ) := 6*b+3

theorem lengths (us : List (State b)) (good : ∀ u ∈ us, Good u) :
    (pack us).length ≤ 1 + us.length * (keyWidth b+1) ∧
    checks us ≤ 1 + us.length * decisions b := by
  induction us with
  | nil => simp [pack,checks]
  | cons u us ih =>
    have h := good u (by simp)
    obtain ⟨bits,tests⟩ := ih (fun v hv => good v (List.mem_cons_of_mem _ hv))
    have key := key_length u h
    have tags : tagChecks (payload u) + 1 ≤ decisions b := by
      have hn := h.2.1
      have hm := h.2.2.1
      change u.1+1+(u.2.1+1)+1 ≤ 6*b+3
      omega
    simp only [pack,checks,List.length_cons,List.length_append,Nat.succ_mul]
    constructor <;> omega

theorem stage_cost {α : Type} (step : State b → α → α) (init : α)
    (us : List (State b)) (good : ∀ u ∈ us, Good u) :
    (stage step init us).traffic ≤ (us.length+1) * transfers b ∧
    (stage step init us).control ≤ (us.length+1) * decisions b := by
  obtain ⟨bits,tests⟩ := lengths us good
  have pos : 1 ≤ decisions b := by unfold decisions; omega
  rw [transfers,mul_left_comm (us.length+1) 2]
  rw [two_mul]
  simp only [stage_eq,Nat.succ_mul]
  constructor <;> omega

/-- A unary node stages one child. At a join the entire right table,
including its stop, is staged afresh for each left row. -/
def positions (b inner : ℕ) := (states b+1) + states b * inner

def nodeLimit (b : ℕ) := 4 * 2^attemptBits b

theorem joint_limit (b : ℕ) : positions b (positions b 0) ≤ nodeLimit b := by
  have pos : 1 ≤ states b := by
    change 0 < (4*b+2)^(15*b+2)
    positivity
  have two : states b+1 ≤ 2*states b := by omega
  have one : 1 ≤ branches b := Nat.succ_pos _
  have square : states b * states b ≤ 2^attemptBits b := by
    have le := Nat.mul_le_mul_left (states b) one
    rw [mul_one] at le
    exact (Nat.mul_le_mul_left (states b) le).trans (attempts_power b)
  calc
    positions b (positions b 0) = (states b+1)*(states b+1) := by
      unfold positions
      ring
    _ ≤ (2*states b)*(2*states b) := Nat.mul_le_mul two two
    _ = 4 * (states b * states b) := by ring
    _ ≤ nodeLimit b := Nat.mul_le_mul_left 4 square

theorem single_limit (b : ℕ) : positions b 0 ≤ nodeLimit b := by
  apply le_trans _ (joint_limit b)
  simp only [positions,mul_zero,add_zero]
  exact Nat.le_add_right _ _

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.lengths
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.stage_cost
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.joint_limit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.single_limit
