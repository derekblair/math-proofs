import HasseEdgeWriter

/-! Separate the work that is common to every accepted cell from the
first writer pass. The fixed part of the sweep includes the cost of
the rejected offsets and all six slot tests at each accepted offset. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open Odometer SystemTables
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

def edgeWriterAt (w j : ℕ) (k : Fin 6) :=
  writerTicks w 2 2 0 j (fun _ : Fin 6 => 1) k

def edgeWriters (w : ℕ) :=
  ∑ j ∈ Finset.range ((6+1)^2),
    if (tuple 6 2 j).sum ≤ 6 then ∑ k, edgeWriterAt w j k else 0

private def perCell (w i : ℕ) :=
  i * (126 * (9*(w+1)+11)) + finishTicks 168 w i + finishCellTicks w false false + 4*(w+1)

private theorem slot_price (w i u j : ℕ) (ok : (tuple 6 2 j).sum ≤ 6) (k : Fin 6) :
    slotTicks (w+1) (edgeCells w i u j) k.val = edgeWriterAt w j k + (perCell w i + 4) := by
  have price : writerTicks w 2 2 i j (fun _ : Fin 6 => 1) k =
      edgeWriterAt w j k + i * (126 * (9*(w+1)+11)) := by
    induction i with
    | zero => simp [edgeWriterAt]
    | succ i ih => rw [edge_writer_succ w i j k ok, ih, Nat.succ_mul i, Nat.add_assoc]
  rw [slotTicks, dite_eq_left k.isLt]
  simp only [edgeCells, price, edge_order, perCell]
  omega

private theorem emit_price (w i u j : ℕ) (ok : (tuple 6 2 j).sum ≤ 6) :
    emitTicks (w+1) (edgeCells w i u j) =
      39 + (∑ k, edgeWriterAt w j k) + 6 * perCell w i := by
  rw [emitTicks, ← Fin.sum_univ_eq_sum_range (slotTicks (w+1) (edgeCells w i u j))]
  simp only [slot_price w i u j ok, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

private theorem control : bankTicks 6 2 (fun _ => 39) = 3623 := by
  simp only [bankTicks, offsetTicks, ← Minor.sum_range_list]
  decide +kernel

private theorem bank_price (w i u : ℕ) :
    bankTicks 6 2 (fun j => emitTicks (w+1) (edgeCells w i u j)) =
      3623 + edgeWriters w + 168 * perCell w i := by
  let xs := tuple 6 2
  have term (j : ℕ) :
      boundedTicks (xs j) 6 (emitTicks (w+1) (edgeCells w i u j)) +
          decrementTicks (6+1) (xs j) + 1 =
        boundedTicks (xs j) 6 39 + decrementTicks (6+1) (xs j) + 1 +
          (if (xs j).sum ≤ 6 then ∑ k, edgeWriterAt w j k else 0) +
          (if (xs j).sum ≤ 6 then 6*1 else 0) * perCell w i := by
    unfold boundedTicks
    by_cases ok : (xs j).sum ≤ 6
    · rw [emit_price w i u j ok]
      simp only [ite_eq_left ok, Nat.mul_one]
      omega
    · simp only [ite_eq_right ok, Nat.zero_mul, Nat.add_zero]
  rw [← control, ← edge_slot_counts.1]
  unfold xs at term
  simp only [bankTicks, offsetTicks, term, edgeWriters, Clock.chargedSlots]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
  omega

/-- Include one loop guard, bank replacement and the two external
counter adjustments. Here w excludes the sign bit. -/
def edgeAdvance (w : ℕ) :=
  edgeWriters w + 336 * Det.detTicks 168 w +
    1008*(w+1)^2 + 9493019*(w+1) + 40937

def edgeSlope (w : ℕ) := 192024*(w+1) + 234696

theorem edge_advance_price (w i u : ℕ) :
    bankTicks 6 2 (fun j => emitTicks (w+1) (edgeCells w i u j)) +
        (3 * bankLength 6 2 (w+1) + 2 + 1) + 1 + (11*w+25) =
      edgeAdvance w + i * edgeSlope w := by
  have len : bankLength 6 2 (w+1) = 168*(w+1) := congrArg (· * (w+1)) edge_order
  rw [bank_price, len]
  simp only [edgeAdvance, edgeSlope, perCell, finishTicks, clearCost, levelWordCost,
    positionCost, Routines.mulCost, Mul.ticks, finishCellTicks, Routines.divCost,
    Bool.false_eq_true, ite_false, Div.ticks]
  ring

end HasseCounting.Stack.SampleSweep.Segment
