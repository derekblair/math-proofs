import HasseEdgeVisitChecks

/-! All four grids share the tests at 2 through 60,555,268. At the
short width this is exactly the same integer in each clock. Account for
the rejected first point, the additional endpoints and every replicated
sign bit separately. -/
namespace HasseCounting.Stack
open Minor Minor.Residue
set_option maxHeartbeats 1800000

/-- Inspection sum on the common retained points, at 321 bits. -/
def edgeTail := ∑ i ∈ Finset.range 60555267, edgeVisits (i+2) (inspection 320)

theorem edge_tail_bounds : 1575950823675 ≤ edgeTail ∧ edgeTail ≤ 505880214399675 := by
  have point (i : ℕ) : 26025 ≤ edgeVisits (i+2) (inspection 320) ∧
      edgeVisits (i+2) (inspection 320) ≤ 321 * 26025 := by
    rw [← visit_count]
    exact edge_short_point (i+2)
  have bounds (n : ℕ) (f : ℕ → ℕ) (h : ∀ i, 26025 ≤ f i ∧ f i ≤ 321 * 26025) :
      n * 26025 ≤ ∑ i ∈ Finset.range n, f i ∧
      (∑ i ∈ Finset.range n, f i) ≤ n * (321 * 26025) := by
    have lo := Finset.sum_le_sum (s := Finset.range n) (fun i _ => (h i).1)
    have hi := Finset.sum_le_sum (s := Finset.range n) (fun i _ => (h i).2)
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at lo hi
    exact ⟨lo,hi⟩
  exact bounds 60555267 (fun i => edgeVisits (i+2) (inspection 320)) point

/-- Integer remainders and byte counts suffice. No matrix determinants
depend on the point index in the sum on the right. -/
theorem edge_tail_residues :
    edgeTail = ∑ i ∈ Finset.range 60555267,
      Residue.total (fun x => fastInspection 320 (recover (i+2) x)) := by
  have point (i : ℕ) (hi : i ∈ Finset.range 60555267) :=
    short_total (t := i+2) (by have := Finset.mem_range.mp hi; omega)
  exact Finset.sum_congr rfl point

/-- The remaining sum has 25,659 visits per point. Each discarded
affine visit has already been charged on the entire retained interval. -/
def edgeRemainder :=
  Residue.total fun x => if Affine.selected x then 0 else
    ∑ i ∈ Finset.range 60555267, fastInspection 320 (recover (i+2) x)

theorem edge_tail_split : edgeTail = 2961841881949 + edgeRemainder := by
  rewrite [edge_tail_residues, ← affine_charge, edgeRemainder, ← total_add]
  refine (total_sum 60555267 (fun i x => fastInspection 320 (recover (i+2) x))).trans ?_
  refine congrArg Residue.total ?_
  funext x
  have part := Affine.split_cost x
  unfold Affine.length at part
  -- The unselected branch on the right contains the same sum.
  refine part.trans ?_
  by_cases h : Affine.selected x = true
  · simp only [Affine.remaining, ite_eq_left h, Finset.sum_const_zero]
  · simp only [Affine.remaining, ite_eq_right h]

theorem edge_remaining_count :
    Residue.total (fun x => if Affine.selected x then 0 else 1) = 25659 := by
  have full : Residue.total (fun _ => 1) = 26025 :=
    (edge_total (by decide : 1 ≤ 60555271) (fun _ => 1)).symm.trans visit_count
  have add : (fun x => (if Affine.selected x then 1 else 0) +
      (if Affine.selected x then 0 else 1)) = (fun _ : ℤ => (1:ℕ)) := by
    funext x
    split <;> rfl
  have both := total_add (fun x => if Affine.selected x then 1 else 0)
    (fun x => if Affine.selected x then 0 else 1)
  rw [add, full, affine_count] at both
  omega

private theorem initial :
    Layout.gridVisits 2 3 (inspection 320) = 2848955 + edgeTail := by
  -- Keep both the range and its total symbolic during the rewrite.
  have split (n t : ℕ) (size : Layout.points 2 3 = n+1)
      (rest : t = ∑ i ∈ Finset.range n, edgeVisits (i+2) (inspection 320)) :
      Layout.gridVisits 2 3 (inspection 320) = 2848955 + t := by
    unfold Layout.gridVisits
    rewrite [size, Finset.sum_range_succ', Nat.add_comm, rest, ← first_charge]
    rfl
  exact split 60555267 edgeTail (by decide) rfl

private theorem extend (n : ℕ) :
    Layout.gridVisits 2 (n+1) (inspection 320) =
      Layout.gridVisits 2 n (inspection 320) + edgeVisits (Layout.points 2 n+1) (inspection 320) := by
  unfold Layout.gridVisits
  rewrite [Layout.points_succ, Finset.sum_range_succ]; rfl

private theorem at_four :
    Layout.gridVisits 2 4 (inspection 320) = 6031413 + edgeTail := by
  have step (t : ℕ) (prior : Layout.gridVisits 2 3 (inspection 320) = 2848955 + t) :
      Layout.gridVisits 2 4 (inspection 320) = 6031413 + t := by
    have endpt : edgeVisits (Layout.points 2 3+1) (inspection 320) = 3182458 := last_charge_4
    rewrite [extend 3, prior, endpt, Nat.add_right_comm]
    rfl
  exact step edgeTail initial

private theorem at_five :
    Layout.gridVisits 2 5 (inspection 320) = 9193121 + edgeTail := by
  have step (t : ℕ) (prior : Layout.gridVisits 2 4 (inspection 320) = 6031413 + t) :
      Layout.gridVisits 2 5 (inspection 320) = 9193121 + t := by
    have endpt : edgeVisits (Layout.points 2 4+1) (inspection 320) = 3161708 := last_charge_5
    rewrite [extend 4, prior, endpt, Nat.add_right_comm]
    rfl
  exact step edgeTail at_four

private theorem at_six :
    Layout.gridVisits 2 6 (inspection 320) = 12376540 + edgeTail := by
  have step (t : ℕ) (prior : Layout.gridVisits 2 5 (inspection 320) = 9193121 + t) :
      Layout.gridVisits 2 6 (inspection 320) = 12376540 + t := by
    have endpt : edgeVisits (Layout.points 2 5+1) (inspection 320) = 3183419 := last_charge_6
    rewrite [extend 5, prior, endpt, Nat.add_right_comm]
    rfl
  exact step edgeTail at_five

theorem edge_inspections_3 :
    Layout.gridInspections 2 3 = 319706126567308333380 + edgeTail := by
  have step (t : ℕ) (prior : Layout.gridVisits 2 3 (inspection 320) = 2848955 + t) :
      Layout.gridInspections 2 3 = 319706126567308333380 + t := by
    rewrite [edge_drain_split edge_signs 3 (by decide), prior, ← Nat.add_assoc]
    rfl
  exact step edgeTail initial

theorem edge_inspections_4 :
    Layout.gridInspections 2 4 = 319706137126458983547 + edgeTail := by
  have step (t : ℕ) (prior : Layout.gridVisits 2 4 (inspection 320) = 6031413 + t) :
      Layout.gridInspections 2 4 = 319706137126458983547 + t := by
    rewrite [edge_drain_split edge_signs 4 (by decide), prior, ← Nat.add_assoc]
    rfl
  exact step edgeTail at_four

theorem edge_inspections_5 :
    Layout.gridInspections 2 5 = 319706147685609787336 + edgeTail := by
  have step (t : ℕ) (prior : Layout.gridVisits 2 5 (inspection 320) = 9193121 + t) :
      Layout.gridInspections 2 5 = 319706147685609787336 + t := by
    rewrite [edge_drain_split edge_signs 5 (by decide), prior, ← Nat.add_assoc]
    rfl
  exact step edgeTail at_five

theorem edge_inspections_6 :
    Layout.gridInspections 2 6 = 319706158244760787208 + edgeTail := by
  have step (t : ℕ) (prior : Layout.gridVisits 2 6 (inspection 320) = 12376540 + t) :
      Layout.gridInspections 2 6 = 319706158244760787208 + t := by
    rewrite [edge_drain_split edge_signs 6 (by decide), prior, ← Nat.add_assoc]
    rfl
  exact step edgeTail at_six

end HasseCounting.Stack
