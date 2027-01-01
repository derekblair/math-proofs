import HasseEdgeWriteSplit

/-! The counter split uses stride six for a column and eight for a
row. Check the cost of finding each offset once, then reuse it for all
addresses with that quotient. The column charge includes saving it. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Write
open SystemTables
set_option maxRecDepth 8000
set_option maxHeartbeats 24000000

private def columns : List ℕ :=
  [24898,24982,25063,25141,25216,25288,25357,25405,25468,25528,25585,25639,
   25690,25723,25768,25810,25849,25885,25906,25936,25963,25987,25999,26017,
   26032,26038,26047,26050]

private def rows : List ℕ :=
  [13341,13404,13464,13521,13575,13626,13659,13704,13746,13785,13821,13842,
   13872,13899,13923,13935,13953,13968,13974,13983,13986]

private theorem colSearch (i : Fin 28) :
    findBlockTicks 6 2 i.val = columns.getD i.val 0 := by
  simp only [findBlockTicks, bankTicks, Odometer.offsetTicks, findStepTicks, keepTicks,
    rankRoundTicks, ← Minor.sum_range_list]
  fin_cases i <;> decide +kernel

private theorem rowSearch (i : Fin 21) :
    findBlockTicks 5 2 i.val = rows.getD i.val 0 := by
  simp only [findBlockTicks, bankTicks, Odometer.offsetTicks, findStepTicks, keepTicks,
    rankRoundTicks, ← Minor.sum_range_list]
  fin_cases i <;> decide +kernel

private theorem columns_total : (∑ p, columnCharge p) = 4446372 := by
  have find (p : Address) : findBlockTicks 6 2 (p.val/6) = columns.getD (p.val/6) 0 := by
    have h := p.isLt.trans_eq edge_order
    exact colSearch ⟨p.val/6, by omega⟩
  simp only [columnCharge, decodeColumnTicks, decodeBlockTicks, find, ← List.sum_ofFn]
  decide +kernel

private theorem rows_total : (∑ q, rowCharge q) = 2442132 := by
  have find (q : Address) :
      findBlockTicks (6-1) 2 (q.val/(6+2)) = rows.getD (q.val/(6+2)) 0 := by
    have h := q.isLt.trans_eq edge_order
    exact rowSearch ⟨q.val/(6+2), by omega⟩
  simp only [rowCharge, decodeRowTicks, decodeBlockTicks, find, ← List.sum_ofFn]
  decide +kernel

private theorem marks (j k : ℕ) :
    (∑ p : Address, markTicks 6 2 j k p.val) =
      168 * keepTicks 6 2 j +
        ((List.range 168).map (compareTicks 6 ((blocks 6 2).idxOf (roundOffset 6 2 j)) k)).sum := by
  simp only [markTicks, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (compareTicks 6 ((blocks 6 2).idxOf (roundOffset 6 2 j)) k),
    edge_order, Minor.sum_range_list]

private theorem fixed_total : fixedTotal = 6306236496 := by
  simp only [fixedTotal, fixed, marks]
  simp only [measureTicks, bankTicks, Odometer.offsetTicks, keepTicks, rankRoundTicks,
    ← List.sum_ofFn, ← Minor.sum_range_list]
  decide +kernel

theorem address_rates :
    fixedTotal = 6306236496 ∧ (∑ p, columnCharge p) = 4446372 ∧ (∑ q, rowCharge q) = 2442132 :=
  ⟨fixed_total, columns_total, rows_total⟩

end HasseCounting.Stack.SampleSweep.Segment.Write
