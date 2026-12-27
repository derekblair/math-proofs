import HasseEntryLiteral

/-! All inputs have a first paired interpolation, even if the first
trial fails. Compute its index directly from the valid trials. No
segment proposal or evaluation of an earlier coefficient is needed. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

def firstCut (I : Input) : Cut := ⟨0, (Loop.indices I).headD 0, 0⟩

private theorem has_first (I : Input) : Loop.indices I ≠ [] := by
  intro empty
  have pos := Loop.visits_pos I
  rw [← Loop.visits_eq] at pos
  apply (Nat.ne_of_gt pos)
  apply Finset.sum_eq_zero
  intro i hi
  apply ite_eq_right
  intro good
  have mem : i ∈ Loop.indices I :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (Finset.mem_range.mp hi), good⟩
  rw [empty] at mem
  exact List.not_mem_nil mem

private theorem first_subtotal (I : Input) (j : ℕ) (js : List ℕ)
    (order : Loop.indices I = j :: js) : Loop.subtotal I j = 0 := by
  have sorted : (Loop.indices I).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have bound : j ∈ Loop.indices I := by rw [order]; exact List.mem_cons_self
  have size : j < Loop.rounds I := List.mem_range.mp (List.mem_filter.mp bound).1
  rw [order] at sorted
  unfold Loop.subtotal
  apply Finset.sum_eq_zero
  intro i hi
  have lt := Finset.mem_range.mp hi
  apply ite_eq_right
  intro good
  have mem : i ∈ Loop.indices I :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (lt_trans lt size), good⟩
  rw [order] at mem
  rcases List.mem_cons.mp mem with eq | later
  · exact lt.ne eq
  · exact lt_asymm lt ((List.pairwise_cons.mp sorted).1 i later)

theorem first_visit (I : Input) :
    ∃ n, Trace pairedCode (some .header) (slots (encodeInput I) [] [] [])
      (some pairedSite.beginAt) (Replay.store (callCells I (firstCut I))) n := by
  obtain ⟨w, idx, sums, ok, _, _⟩ := paired_schedule I
  cases cuts : w.cuts with
  | nil =>
    rw [cuts] at idx
    exact (has_first I idx.symm).elim
  | cons d ds =>
    obtain ⟨steps, j, x⟩ := d
    rw [cuts] at idx sums ok
    have order : Loop.indices I = j :: ds.map Cut.index := idx.symm
    rw [order] at sums
    simp only [List.map_cons] at sums
    have zero : x = 0 := by
      have head : x = Loop.subtotal I j := (List.cons.inj sums).1
      exact head.trans (first_subtotal I j _ order)
    subst x
    rw [callCells_eq, firstCut, order]
    exact ⟨_, (checked_entry [] ⟨steps,j,0⟩ ds ok).2⟩

/-- Starting from these executable cells, the remaining run includes
every later call and the transition into the specified halted store. -/
theorem first_suffix (I : Input) :
    ∃ n ≤ pairedTicks I,
      Trace pairedCode (some .header) (slots (encodeInput I) [] [] [])
        (some pairedSite.beginAt) (Replay.store (callCells I (firstCut I))) n ∧
      Trace pairedCode (some pairedSite.beginAt) (Replay.store (callCells I (firstCut I)))
        none (slots [] [] [] (encodeCount (count I))) (pairedTicks I - n) := by
  obtain ⟨n, front⟩ := first_visit I
  obtain ⟨le, rest⟩ := entry_drop_prefix front (paired_exact I)
  exact ⟨n, le, front, rest⟩

end HasseCounting.Stack.SampleSweep.Segment
