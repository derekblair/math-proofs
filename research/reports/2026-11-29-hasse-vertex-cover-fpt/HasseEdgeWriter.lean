import HasseEdgeSystem

/-! A later level changes one column of the writer clock. Of its 168
rows, the 126 convolution equations each convert one more unary cell.
The other rows and the whole ordinary table keep their prices. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open Odometer SystemTables CoMoMRecursiveEvaluator CoMoMSquareSystem
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

private theorem backward_sum {n : ℕ} (g : ℕ → ℕ) (f : Fin n → ℕ)
    (eq : ∀ a (ha : a < n), g a = f ⟨n-a-1, by omega⟩) :
    (∑ a ∈ Finset.range n, g a) = ∑ p, f p := by
  refine Finset.sum_bij (fun a ha =>
    (⟨n-a-1, by have := Finset.mem_range.mp ha; omega⟩ : Fin n)) ?_ ?_ ?_ ?_
  · exact fun _ _ => Finset.mem_univ _
  · intro a ha b hb e
    have h : n-a-1 = n-b-1 := congrArg Fin.val e
    rw [Finset.mem_range] at ha hb
    omega
  · intro p _
    refine ⟨n-p.val-1, Finset.mem_range.mpr (by omega), ?_⟩
    apply Fin.ext
    change n-(n-p.val-1)-1 = p.val
    omega
  · exact fun a ha => eq a (Finset.mem_range.mp ha)

private theorem populate_sum {n : ℕ} (f : Fin n → Fin n → ℕ) :
    populateTicks n (reverseVisits f) =
      2*n+2 + (((∑ p, ((∑ q, (f p q + 1)) + n + 2 + 1)) + n + 2) + (n+1)) := by
  have cols : (∑ a ∈ Finset.range n, (Layout.columnTicks n (reverseVisits f) a + 1)) =
      ∑ p, ((∑ q, (f p q + 1)) + n + 2 + 1) := by
    refine backward_sum _ _ ?_
    intro a ha
    have rows : (∑ b ∈ Finset.range n, (reverseVisits f a b + 1)) =
        ∑ q, (f ⟨n-a-1, by omega⟩ q + 1) := by
      refine backward_sum _ _ ?_
      intro b hb
      rw [reverseVisits, dite_eq_left (And.intro ha hb)]
    rw [Layout.columnTicks, rows]
  rw [populateTicks, Layout.visitTicks, cols]

private theorem populate_change {n : ℕ} (x : Fin n) (f g : Fin n → Fin n → ℕ)
    (d : Fin n → ℕ) (step : ∀ p q, g p q = f p q + (if p = x then d q else 0)) :
    populateTicks n (reverseVisits g) = populateTicks n (reverseVisits f) + ∑ q, d q := by
  have col (p : Fin n) :
      (∑ q, (g p q + 1)) + n + 2 + 1 =
        (∑ q, (f p q + 1)) + n + 2 + 1 + (if p = x then ∑ q, d q else 0) := by
    by_cases e : p = x
    · simp only [step, ite_eq_left e, Finset.sum_add_distrib]
      omega
    · simp only [step, ite_eq_right e, Nat.add_zero]
  have one : (∑ p : Fin n, if p = x then ∑ q, d q else 0) = ∑ q, d q := by simp
  simp only [populate_sum, col]
  rw [Finset.sum_add_distrib, one]
  omega

private theorem edge_row_increment (w : ℕ) (pos : 0 < 6) :
    (∑ q, scaledIncrement w ((rowIndex 6 2 pos).symm q)) = 126*(9*(w+1)+11) := by
  have size := rowOrder 6 2 pos
  rw [edge_order] at size
  have count : Fintype.card (Fin 6 × OffsetBelow (Alphabet 2) (Fintype.card (Fin 6))) = 126 := by
    rw [Fintype.card_prod, Fintype.card_congr (rowBlocks 6 2 pos)]
    simp only [Fintype.card_fin]
    omega
  rw [Equiv.sum_comp (rowIndex 6 2 pos).symm (scaledIncrement w), Fintype.sum_sum_type]
  simp only [scaledIncrement, Finset.sum_const, Finset.card_univ, smul_eq_mul, count,
    Nat.mul_zero, Nat.add_zero]

/-- The selected column is visited exactly once per row, even when
the value written at that address is zero. -/
theorem edge_writer_succ (w i j : ℕ) (k : Fin 6) (ok : (tuple 6 2 j).sum ≤ 6) :
    writerTicks w 2 2 (i+1) j (fun _ : Fin 6 => 1) k =
      writerTicks w 2 2 i j (fun _ : Fin 6 => 1) k + 126*(9*(w+1)+11) := by
  let idx : Unknown (Alphabet 2) (Fin 6) :=
    (k, ⟨roundOffset 6 2 j, by rwa [Fintype.card_fin, roundDegree]⟩)
  let x := columnIndex 6 2 idx
  have address : x.val = (blocks 6 2).idxOf (roundOffset 6 2 j)*6+k.val := columnIndex_val idx
  let fee := fun l => recordTicks (r := 2) w 2 l j (fun _ : Fin 6 => 1) k
  let pos : 0 < 6 := (Nat.zero_le k.val).trans_lt k.isLt
  let d := fun q => scaledIncrement w ((rowIndex 6 2 pos).symm q)
  have step (p q : Fin (order 6 2)) :
      fee (i+1) p q = fee i p q + (if p = x then d q else 0) := by
    have hit : p.val = (blocks 6 2).idxOf (roundOffset 6 2 j)*6+k.val ↔ p = x := by
      rw [Fin.ext_iff, address]
    simp only [fee, recordTicks, pairTicks, dispatchWordTicks, decide_eq_true_eq, hit]
    by_cases e : p = x
    · simp only [ite_eq_left e, rightTicks, scaledTicks_succ, d]
      omega
    · simp only [ite_eq_right e, Nat.add_zero]
  have raised := populate_change x (fee i) (fee (i+1)) d step
  have price : (∑ q, d q) = 126*(9*(w+1)+11) := edge_row_increment w pos
  rw [price] at raised
  unfold fee at raised
  rw [writerTicks, writerTicks, raised, Nat.add_assoc]

end HasseCounting.Stack.SampleSweep.Segment
