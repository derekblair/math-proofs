import HasseWitnessExact

/-! Produce a short witness for every input. Generation may use the
older schedule finder. Validation never calls it and never takes an
ordinary step count or an expected halt time as an argument. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def writeSteps : ℕ → PC → Replay.Cells Bus → List Item
  | 0, _, _ => []
  | _+1, none, _ => []
  | n+1, some l, v =>
    let q := pairedCode l
    let u := Replay.issue q v
    .one (Replay.Actions.stamp q (Replay.store v)) :: writeSteps n u.1 u.2

theorem write_steps (I : Input) (y : List Bool) (n : ℕ) (pc : PC)
    (v : Replay.Cells Bus) (xs : List Item) :
    let u := Replay.run pairedCode n pc v
    checkFrom I y (writeSteps n pc v ++ xs) pc v = checkFrom I y xs u.2.1 u.2.2 ∧
      (writeSteps n pc v).length = n - u.1 := by
  induction n generalizing pc v with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    cases pc with
    | none => exact ⟨rfl, (Nat.sub_self _).symm⟩
    | some l =>
      let u := Replay.issue (pairedCode l) v
      obtain ⟨back, len⟩ := ih u.1 u.2
      constructor
      · simpa [writeSteps, checkFrom, Replay.run, u] using back
      · rw [writeSteps, List.length_cons, len]
        exact (Nat.succ_sub (Replay.run_trace pairedCode n u.1 u.2).1).symm

def quoteVisit (I : Input) (d : Cut) :=
  let t := durations I d
  Item.visit d.index d.acc t.grid t.production t.reconstruction

private theorem quote_ok (I : Input) (y : List Bool) (d : Cut)
    (pc : PC) (v : Replay.Cells Bus) (xs : List Item)
    (enter : pc = some pairedSite.beginAt) (valid : Valid I d)
    (start : Replay.store v = before I d) (acc : d.acc = Loop.subtotal I d.index)
    (more : checkFrom I y xs (some pairedSite.next) (resume I d v) = true) :
    checkFrom I y (quoteVisit I d :: xs) pc v = true := by
  have fees : price I d (durations I d).grid (durations I d).production
      (durations I d).reconstruction = true := by simp [price]
  simp only [quoteVisit, checkFrom, Bool.and_eq_true, entry_iff]
  exact ⟨⟨⟨⟨⟨enter, valid⟩, start⟩, acc⟩, fees⟩, more⟩

def record (I : Input) (last : ℕ) : List Cut → PC → Replay.Cells Bus → List Item
  | [], pc, v => writeSteps last pc v
  | d :: ds, pc, v =>
    let u := Replay.run pairedCode d.steps pc v
    writeSteps d.steps pc v ++
      quoteVisit I d :: record I last ds (some pairedSite.next) (resume I d u.2.2)

theorem record_valid (I : Input) (y : List Bool) (last : ℕ) (ds : List Cut)
    (pc : PC) (v : Replay.Cells Bus)
    (sums : ds.map Cut.acc = (ds.map Cut.index).map (Loop.subtotal I))
    (ok : replay pairedSite I y 0 last ds pc v = true) :
    checkFrom I y (record I last ds pc v) pc v = true ∧
      (record I last ds pc v).length = outside last ds + ds.length := by
  induction ds generalizing pc v with
  | nil =>
    simp only [replay, Bool.and_eq_true, beq_iff_eq, Replay.accepts_iff] at ok
    obtain ⟨used, stop, out⟩ := ok
    obtain ⟨back, len⟩ := write_steps I y last pc v []
    rw [List.append_nil] at back
    rw [record, back, checkFrom, Replay.accepts_iff, len, used, Nat.sub_zero]
    exact ⟨⟨stop, out⟩, rfl⟩
  | cons d ds ih =>
    simp only [List.map_cons, List.cons.injEq] at sums
    simp only [replay, Nat.add_zero, Bool.and_eq_true, atCall_iff] at ok
    obtain ⟨⟨⟨⟨used, enter⟩, valid⟩, start⟩, more⟩ := ok
    obtain ⟨checked, size⟩ := ih _ _ sums.2 more
    rw [record, List.length_append, List.length_cons, (write_steps I y d.steps pc v _).1,
      (write_steps I y d.steps pc v []).2, used, Nat.sub_zero]
    constructor
    · exact quote_ok I y d _ _ _ enter valid start sums.1 checked
    · change (record I last ds (some pairedSite.next)
        (resume I d (Replay.run pairedCode d.steps pc v).2.2)).length = _ at size
      rw [size]
      simp only [outside, List.map_cons, List.sum_cons, List.length_cons]
      omega

end HasseCounting.Stack.SampleSweep.Segment.Witness
