import HasseEdgePivots

/-! An exact magnitude check, independent of the phase product.
For x and y the first two sampled columns, take the entries, the
differences, the two-column minors and the minors augmented by ones.
The sign in machine order is minus the sign of this product. -/
namespace HasseCounting.Stack.Pivot
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

def expand (ps : List Coeffs) := ps.foldl times [1]

private theorem fold_value (z : ℤ) (p : Coeffs) (ps : List Coeffs) :
    value z (ps.foldl times p) = value z p * (ps.map (value z)).prod := by
  induction ps generalizing p with
  | nil => simp
  | cons q ps ih =>
    rw [List.foldl_cons, ih, value_times, List.map_cons, List.prod_cons, mul_assoc]

theorem value_expand (z : ℤ) (ps : List Coeffs) :
    value z (expand ps) = (ps.map (value z)).prod := by
  rw [expand, fold_value]
  simp [value]

private def minus (p q : Coeffs) := plus p (q.map (fun x => -x))

private def cross (a b c d : Coeffs) := minus (times a d) (times b c)

private def sample (j i : ℕ) : Coeffs :=
  [SampleSweep.sampleEntry 2 5 i j, Grid.powerZ i j]

def factors : List Coeffs :=
  let x := sample 0
  let y := sample 1
  let rows := List.range 6
  rows.map x ++ rows.map y ++ rows.flatMap fun i =>
    rows.flatMap fun j =>
      if i < j then
        [minus (x j) (x i), minus (y j) (y i), cross (x i) (y i) (x j) (y j)] ++
          ((rows.filter (fun k => decide (j < k))).map fun k =>
            cross (minus (x i) (x k)) (minus (y i) (y k))
              (minus (x j) (x k)) (minus (y j) (y k)))
      else []

theorem factor_count : factors.length = 77 ∧ (expand factors).length = 113 := by
  decide +kernel

private def diagL (i : Fin 168) := atCol i (lower i)
private def diagU (i : Fin 168) := component cached i (lower i)

/- This is a coefficient comparison. The four cancellations of
leading terms in the upper pivots may leave trailing zeros. -/
set_option maxHeartbeats 24000000 in
private theorem cancellation :
    (plus (expand (List.ofFn diagU))
      (times (expand (List.ofFn diagL)) (expand factors))).all (fun x => decide (x = 0)) = true := by
  decide +kernel

private theorem value_diag (z : ℤ) (d : Fin 168 → Coeffs) :
    value z (expand (List.ofFn d)) = ∏ i, value z (d i) := by
  rw [value_expand, List.map_ofFn, List.prod_ofFn] <;> rfl

theorem determinant_eq (t : ℕ) (ht : 2 ≤ t) :
    SampleSweep.Segment.edgeDet t = -value ((t : ℤ)-5) (expand factors) := by
  let z := (t : ℤ)-5
  have zero := value_zero z _ cancellation
  rw [value_plus, value_times, value_diag, value_diag] at zero
  simp only [diagU, value_component] at zero
  change (∏ i, table z (fun k => combine cached (lower k)) i i) +
    (∏ i, table z lower i i) * value z (expand factors) = 0 at zero
  obtain ⟨nz, eq, _⟩ := pivot_products cached lower direction pivot_rows t ht
  rw [eq, show (table z cached).det = SampleSweep.Segment.edgeDet t from cached_det t] at zero
  apply mul_left_cancel₀ nz
  rw [mul_neg]
  exact (eq_neg_iff_add_eq_zero).mpr zero

end HasseCounting.Stack.Pivot

namespace HasseCounting.Stack.SampleSweep.Segment

theorem edge_det_factors (t : ℕ) (ht : 2 ≤ t) :
    edgeDet t = -(Pivot.factors.map (Pivot.value ((t : ℤ)-5))).prod := by
  rw [Pivot.determinant_eq t ht, Pivot.value_expand]

end HasseCounting.Stack.SampleSweep.Segment
