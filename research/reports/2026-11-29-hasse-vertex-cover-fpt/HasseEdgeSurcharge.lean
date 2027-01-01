import HasseArithmeticClock

/-! A change common to the slots of one offset propagates through
the actual tests, including rejected tuples. Count how often each
operand of the division can be negative on a two-label core. -/
namespace HasseCounting.Stack.SampleSweep
open Odometer CoMoMRecursiveEvaluator
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

namespace Clock
variable {M : ℕ}

def chargedSlots (M r : ℕ) (rate : ℕ → ℕ) :=
  ∑ j ∈ Finset.range ((M+1)^r), if (tuple M r j).sum ≤ M then M * rate j else 0

private theorem emit_add (W a : ℕ) (f : Fin M → ℕ) :
    emitTicks W (fun k => f k + a) = emitTicks W f + M*a := by
  have sum : (∑ i ∈ Finset.range M, SampleSweep.slotTicks W (fun k => f k + a) i) =
      ∑ i ∈ Finset.range M, (SampleSweep.slotTicks W f i + a) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [SampleSweep.slotTicks, dite_eq_left (Finset.mem_range.mp hi)]
    omega
  rw [emitTicks, emitTicks, sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, smul_eq_mul]
  omega

private theorem bank_add (r W a : ℕ) (f : ℕ → Fin M → ℕ) (rate : ℕ → ℕ) :
    bankTicks M r (fun j => emitTicks W (fun k => f j k + rate j*a)) =
      bankTicks M r (fun j => emitTicks W (f j)) + chargedSlots M r rate * a := by
  let cost := fun j => boundedTicks (tuple M r j) M (emitTicks W (f j)) +
    decrementTicks (M+1) (tuple M r j) + 1
  have term (j : ℕ) :
      boundedTicks (tuple M r j) M (emitTicks W (fun k => f j k + rate j*a)) +
          decrementTicks (M+1) (tuple M r j) + 1 =
        cost j + (if (tuple M r j).sum ≤ M then M * rate j else 0) * a := by
    unfold cost boundedTicks
    rw [emit_add]
    by_cases h : (tuple M r j).sum ≤ M
    · simp only [ite_eq_left h, Nat.mul_assoc]
      omega
    · simp only [ite_eq_right h, Nat.zero_mul, Nat.add_zero]
  simp only [bankTicks, offsetTicks, term]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  unfold cost chargedSlots
  omega

/-- Charge the extra work only at accepted offsets and once per level. -/
theorem level_add (r W a : ℕ) (f : CellTicks M) (rate : ℕ → ℕ) (l q : ℕ) :
    levelTicks r W (fun i t j k => f i t j k + rate j*a) l q =
      levelTicks r W f l q + q * chargedSlots M r rate * a := by
  induction q generalizing l with
  | zero => simp [levelTicks]
  | succ q ih =>
    simp only [levelTicks]
    rw [bank_add r W a (f l q) rate, ih, Nat.succ_mul q, Nat.add_mul]
    omega

end Clock

namespace Segment
open SystemTables

def edgeRate (j : ℕ) :=
  if supportBit 6 (r := 2) (fun _ => 1) j = 0 then 2 else 4

/-- Each of the 28 retained offsets has six divisors. Only offsets
in the unit square also give six nonzero numerators. -/
theorem edge_slot_counts :
    Clock.chargedSlots 6 2 (fun _ => 1) = 168 ∧
    Clock.chargedSlots 6 2 (fun j => if supportBit 6 (r := 2) (fun _ => 1) j = 0
      then 0 else 1) = 24 ∧
    Clock.chargedSlots 6 2 edgeRate = 384 := by
  simp only [Clock.chargedSlots, ← Minor.sum_range_list]
  decide +kernel

def edgeDet (t : ℕ) := baseDet 2 2 t (fun _ : Fin 6 => 1) (by decide)

def edgeCells (w : ℕ) : CellTicks 6 := fun i _ j k =>
  writerTicks w 2 2 i j (fun _ => 1) k +
    (finishTicks (order 6 2) w i + finishCellTicks w false false)

theorem edge_level_price (w t q : ℕ) :
    levelTicks 2 (w+1) (arithmeticCells w 2 t (fun _ : Fin 6 => 1)
      (fun _ : Alphabet 2 => 1)) 0 q =
    levelTicks 2 (w+1) (edgeCells w) 0 q + (if edgeDet t < 0 then q*384*(w+2) else 0) := by
  have cells : arithmeticCells w 2 t (fun _ : Fin 6 => 1) (fun _ : Alphabet 2 => 1) =
      fun i u j k => edgeCells w i u j k + edgeRate j * (if edgeDet t < 0 then w+2 else 0) := by
    funext i u j k
    unfold edgeDet
    by_cases neg : baseDet 2 2 t (fun _ : Fin 6 => 1) (by decide) < 0 <;>
      simp [arithmeticCells, cramerTicks, edgeCells, edgeRate, neg, Nat.add_assoc]
  rw [cells, Clock.level_add, edge_slot_counts.2.2, mul_ite, Nat.mul_zero]

end Segment
end HasseCounting.Stack.SampleSweep
