import HasseEdgeSystem
import HasseEdgeTriangular

/-! Recover the sparse matrix from the two kinds of machine rows.
Only a simultaneous reindexing and two even permutations intervene
between its determinant and the determinant used at division. -/
namespace HasseCounting.Stack.Pivot
open CoMoMRecursiveEvaluator CoMoMSquareSystem SampleSweep
  SampleSweep.SystemTables SampleSweep.Segment
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000

private abbrev Cell := Unknown (Alphabet 2) (Fin 6)
private abbrev Equation := Row (Alphabet 2) (Fin 6)

-- Keep transport of the bounds out of the computed index values.
private def sizeIndex : Fin (order 6 2) ≃ Fin 168 where
  toFun i := ⟨i.val, i.isLt.trans_eq edge_order⟩
  invFun i := ⟨i.val, i.isLt.trans_eq edge_order.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def columns := (columnIndex 6 2).trans sizeIndex
private def equations := (rowIndex 6 2 (by decide)).trans sizeIndex

private def affine (s : ℤ) (k : Fin 6) (u : Alphabet 2) : Coeffs :=
  [s * coefficients 6 2 2 5 k u, s * Grid.powerZ k (Exec.number 2 u)]

private theorem affine_eq (t : ℕ) (s : ℤ) (k : Fin 6) (u : Alphabet 2) :
    value ((t : ℤ)-5) (affine s k u) = s * coefficients 6 2 2 t k u := by
  simp only [affine, value, coefficients, sampleEntry]
  push_cast
  ring

private def sparseRow (c : Cell ≃ Fin 168) : Equation → Sparse 168
  | .inl (k,a) => (c (k,liftBelow a), [1]) :: List.ofFn (fun i : Fin 2 =>
      let u := (Exec.number 2).symm i
      (c (k,liftStep a u), affine (-1) k u))
  | .inr (u,a) => List.ofFn (fun k : Fin 6 => (c (k,liftStep a u), affine 1 k u))

private theorem list_entry (z : ℤ) (j : Fin 168) (xs : Sparse 168) :
    entry z xs j = (xs.map (fun x => if x.1 = j then value z x.2 else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k,p⟩ := x
    rw [entry_cons, ih, List.map_cons, List.sum_cons]

private theorem at_index (c : Cell ≃ Fin 168) (j : Fin 168) (x : Cell) (b : ℤ) :
    (if c x = j then b else 0) = b * (Pi.single (c.symm j) 1 : Cell → ℤ) x := by
  have hit : c x = j ↔ x = c.symm j := by
    constructor
    · intro h
      rw [← h, Equiv.symm_apply_apply]
    · intro h
      rw [h, Equiv.apply_symm_apply]
  by_cases h : x = c.symm j
  · rw [ite_eq_left (hit.mpr h), h]
    simp [Pi.single_apply]
  · rw [ite_eq_right (mt hit.mp h)]
    simp [Pi.single_apply, h, Ne.symm h]

private theorem row_entry (t : ℕ) (c : Cell ≃ Fin 168) (e : Equation) (j : Fin 168) :
    entry ((t : ℤ)-5) (sparseRow c e) j =
      FrameSolve.entry (coefficients 6 2 2 t) (fun _ => 1) (c.symm j) e := by
  rcases e with ⟨k,a⟩ | ⟨u,a⟩
  · rw [sparseRow, entry_cons, list_entry, List.map_ofFn, List.sum_ofFn, FrameSolve.entry]
    simp only [Function.comp_def, at_index, affine_eq, neg_one_mul, neg_mul,
      Finset.sum_neg_distrib, value, mul_zero, add_zero, one_mul]
    rw [sub_eq_add_neg, Equiv.sum_comp (Exec.number 2).symm
      (fun u => coefficients 6 2 2 t k u * (Pi.single (c.symm j) 1 : Cell → ℤ) (k,liftStep a u))]
  · rw [sparseRow, list_entry, List.map_ofFn, List.sum_ofFn, FrameSolve.entry]
    simp only [Function.comp_def, at_index, affine_eq, Nat.cast_one, one_mul]

def machineRow (r c : Equiv.Perm (Fin 168)) (i : Fin 168) : Sparse 168 :=
  sparseRow (columns.trans c.symm) (equations.symm (r i))

theorem machine_det (rs cs : List (Fin 168 × Fin 168)) (t : ℕ)
    (hr : parity rs = 1) (hc : parity cs = 1) :
    (table ((t : ℤ)-5) (machineRow (reorder rs) (reorder cs))).det = edgeDet t := by
  let e := (columnIndex 6 2).trans (rowIndex 6 2 (by decide)).symm
  let B : Matrix Cell Cell ℤ := Matrix.of fun a b =>
    FrameSolve.entry (coefficients 6 2 2 t) (fun _ => 1) b (e a)
  have link (i : Fin 168) : e (columns.symm i) = equations.symm i := by
    change (rowIndex 6 2 (by decide)).symm
      (columnIndex 6 2 ((columnIndex 6 2).symm (sizeIndex.symm i))) = _
    rw [Equiv.apply_symm_apply] <;> rfl
  have eq : table ((t : ℤ)-5) (machineRow (reorder rs) (reorder cs)) =
      (B.submatrix columns.symm columns.symm).submatrix (reorder rs) (reorder cs) := by
    ext i j
    rw [table, Matrix.of_apply, machineRow, row_entry, ← link] <;> rfl
  rw [eq, det_even _ _ _ hr hc, Matrix.det_submatrix_equiv_self, edgeDet, baseDet_eq] <;> rfl

end HasseCounting.Stack.Pivot
