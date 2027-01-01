import URMRibbonSolver

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open Routing Dense Linker

theorem walk_le (n m r : ℕ) :
    reserve n m r+m*probeReserve n m r ≤ 128*HeadTape.charge n m r m := by
  have a : readCost n m r+writeCost n m r+r+2 ≤ HeadTape.evalFee n m r+(r+2) := by
    rw [HeadTape.eval_closed]
    omega
  have b := Nat.mul_le_mul_left (m+1) a
  have c : m ≤ (m+1)*(HeadTape.evalFee n m r+(r+2)) :=
    (Nat.le_succ m).trans (le_mul_of_one_le_right (Nat.zero_le _) (by omega))
  have total : reserve n m r+m*probeReserve n m r =
      64*((m+1)*(readCost n m r+writeCost n m r+r+2))+64*(m*bankSize n m)+64*m := by
    unfold probeReserve reserve
    ring
  rw [total,HeadTape.charge_closed,mul_assoc 10 m]
  omega

/-- On rejection the old ledger already includes the disabled
cell. Bound the bank separately by the original dense input. -/
theorem price_le {m : ℕ} {α : Type} (B : ℕ) (x : Allocation.Run m) (n g : ℕ)
    (s : Streams m) (k : Bus (m+1)) (marker move : ℕ) (select : Maps m → Measured α) :
    price B n g s ≤ 204*invoice x n g s k marker move select+32*bankSize n m+18 := by
  have a := setup_le B n m g
  cases h : (HeadTape.screen g s.input false).1 with
  | true =>
    have c := reject_le n m
    simp only [price,invoice,Pulse.sessionBill,Pulse.session_eq,h,if_true]
    omega
  | false =>
    have d := marker_le n m
    have b := walk_le n m s.steps
    have c := Pulse.rejection_room n m s.steps
    simp only [price,invoice,Pulse.sessionBill,Pulse.session_eq,h,Bool.false_eq_true,if_false,
      HeadTape.surcharge]
    omega

theorem bank_input {V : Type} [LinearOrder V] [Fintype V] (B : ℕ)
    (td : URMTreewidth.NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :
    let m := td.introEdges.card
    bankSize (Nat.log 2 m+1+B) m ≤ (Allocation.namedInput B td a Q D).length := by
  have edges : td.introEdges.card ≤ (allPairs V).card :=
    Finset.card_le_card (fun e _ => allPairs_mem e)
  intro m
  rw [Allocation.namedInput,List.length_append,Producer.dense_length]
  apply le_trans _ (Nat.le_add_left _ _)
  exact Nat.mul_le_mul edges (Nat.le_add_right _ 2)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.walk_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.price_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.bank_input
