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
  have lo := Finset.sum_le_sum (s := Finset.range 60555267) (fun i _ => (point i).1)
  have hi := Finset.sum_le_sum (s := Finset.range 60555267) (fun i _ => (point i).2)
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at lo hi
  exact ⟨lo,hi⟩

/-- Integer remainders and byte counts suffice. No matrix determinants
depend on the point index in the sum on the right. -/
theorem edge_tail_residues :
    edgeTail = ∑ i ∈ Finset.range 60555267,
      Residue.total (fun x => fastInspection 320 (recover (i+2) x)) := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have lt := Finset.mem_range.mp hi
  exact short_total (by omega)

private theorem initial :
    Layout.gridVisits 2 3 (inspection 320) = 2848955 + edgeTail := by
  change (∑ i ∈ Finset.range (60555267+1), edgeVisits (i+1) (inspection 320)) = _
  rw [Finset.sum_range_succ', first_charge, Nat.add_comm] <;> rfl

private theorem extend (n : ℕ) :
    Layout.gridVisits 2 (n+1) (inspection 320) =
      Layout.gridVisits 2 n (inspection 320) + edgeVisits (Layout.points 2 n+1) (inspection 320) := by
  unfold Layout.gridVisits
  rw [Layout.points_succ, Finset.sum_range_succ] <;> rfl

private theorem at_four :
    Layout.gridVisits 2 4 (inspection 320) = 6031413 + edgeTail := by
  have endpt : edgeVisits (Layout.points 2 3+1) (inspection 320) = 3182458 := last_charge_4
  rw [extend 3, initial, endpt]
  omega

private theorem at_five :
    Layout.gridVisits 2 5 (inspection 320) = 9193121 + edgeTail := by
  have endpt : edgeVisits (Layout.points 2 4+1) (inspection 320) = 3161708 := last_charge_5
  rw [extend 4, at_four, endpt]
  omega

private theorem at_six :
    Layout.gridVisits 2 6 (inspection 320) = 12376540 + edgeTail := by
  have endpt : edgeVisits (Layout.points 2 5+1) (inspection 320) = 3183419 := last_charge_6
  rw [extend 5, at_five, endpt]
  omega

theorem edge_inspections_3 :
    Layout.gridInspections 2 3 = 319706126567308333380 + edgeTail := by
  rw [edge_drain_split edge_signs 3 (by decide), initial, ← Nat.add_assoc] <;> rfl

theorem edge_inspections_4 :
    Layout.gridInspections 2 4 = 319706137126458983547 + edgeTail := by
  rw [edge_drain_split edge_signs 4 (by decide), at_four, ← Nat.add_assoc] <;> rfl

theorem edge_inspections_5 :
    Layout.gridInspections 2 5 = 319706147685609787336 + edgeTail := by
  rw [edge_drain_split edge_signs 5 (by decide), at_five, ← Nat.add_assoc] <;> rfl

theorem edge_inspections_6 :
    Layout.gridInspections 2 6 = 319706158244760787208 + edgeTail := by
  rw [edge_drain_split edge_signs 6 (by decide), at_six, ← Nat.add_assoc] <;> rfl

end HasseCounting.Stack
