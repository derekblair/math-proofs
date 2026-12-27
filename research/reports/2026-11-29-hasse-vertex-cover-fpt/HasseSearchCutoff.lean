import HasseSegmentSearch

/-! Determine both least successful search budgets from the unique
schedule. Count ordinary machine transitions only, including halt. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

variable {L : Type} {P : Program Bus (Label L)} {site : Site P pairedInterpolation}
variable {I : Input} {extra last : ℕ} {y : List Bool}
variable {pc : Option (Label L)} {cells : Replay.Cells Bus}

/-- The time and subtotal in the recovered triple come from observation.
The supplied proof of termination costs no executable search fuel. -/
theorem nextCut_cutoff {d : Cut} {t : ℕ} {u : Store Bus}
    (sum : d.acc = Loop.subtotal I d.index)
    (hit : atCall site I d (Replay.run P (d.steps+extra) pc cells) = true)
    (halt : Trace P (some site.beginAt) (before I d) none u t) (fuel : ℕ) :
    nextCut site I extra d.index fuel pc cells =
      if d.steps+extra ≤ fuel then
        some (fuel-(d.steps+extra), d, Replay.write (.work .out) (resultWord I d)
          (Replay.run P (d.steps+extra) pc cells).2.2)
      else none := by
  obtain ⟨⟨_, valid⟩, store⟩ := (atCall_iff _ _ _ _).mp hit
  have target : atCall site I ⟨0, d.index, d.acc⟩
      (Replay.run P (d.steps+extra) pc cells) = true := hit
  have found := seek_cutoff target halt fuel
  rw [nextCut, partialSum_eq, ← sum, found]
  by_cases enough : d.steps+extra ≤ fuel
  · have dist : fuel-(fuel-(d.steps+extra)) = d.steps+extra := by omega
    simp only [ite_eq_left enough, dist, ite_eq_right (show ¬ d.steps+extra < extra by omega),
      Nat.add_sub_cancel, store, read_subtotal I d valid sum]
  · simp only [ite_eq_right enough]

/-- A replay with the true subtotals determines the result of every
search starting at its initial configuration, including timeouts. -/
theorem discoverFrom_cutoff {cost : Cut → ℕ} (hc : Clock I cost) (ds : List Cut)
    (sums : ds.map Cut.acc = (ds.map Cut.index).map (Loop.subtotal I))
    (ok : replay site I y extra last ds pc cells = true) (fuel : ℕ) :
    discoverFrom site I extra (ds.map Cut.index) fuel pc cells =
      if outside last ds + ds.length * extra ≤ fuel then some ⟨y, last, ds⟩ else none := by
  induction ds generalizing pc cells fuel with
  | nil =>
    simp only [replay, Bool.and_eq_true, beq_iff_eq, Replay.accepts_iff] at ok
    obtain ⟨used, stop, out⟩ := ok
    have tr := (Replay.run_trace P last pc cells).2
    rw [used, Nat.sub_zero, stop, out] at tr
    simpa [outside, discoverFrom] using finishSearch_cutoff tr fuel
  | cons d ds ih =>
    simp only [List.map_cons, List.cons.injEq] at sums
    simp only [replay, Bool.and_eq_true] at ok
    obtain ⟨hit, rest⟩ := ok
    obtain ⟨⟨_, valid⟩, store⟩ := (atCall_iff _ _ _ _).mp hit
    have tail := replay_trace site I y extra last ds _ _ hc rest
    rw [Replay.store_write, store] at tail
    have suffix := ((hc d valid).trace site.placed).append tail
    have step := nextCut_cutoff sums.1 hit suffix fuel
    have total : outside last (d :: ds) + (d :: ds).length * extra =
        outside last ds + ds.length * extra + (d.steps+extra) := by
      simp only [outside, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega
    rw [total, List.map_cons, discoverFrom, step]
    by_cases enough : d.steps+extra ≤ fuel
    · have sub := ih (pc := some site.next)
        (cells := Replay.write (.work .out) (resultWord I d)
          (Replay.run P (d.steps+extra) pc cells).2.2)
        (fuel := fuel-(d.steps+extra)) sums.2 rest
      have fits : outside last ds + ds.length * extra ≤ fuel-(d.steps+extra) ↔
          outside last ds + ds.length * extra + (d.steps+extra) ≤ fuel := by omega
      by_cases room : outside last ds + ds.length * extra + (d.steps+extra) ≤ fuel
      · simp only [ite_eq_left enough, sub, ite_eq_left (fits.mpr room), ite_eq_left room, Option.map_some]
      · simp only [ite_eq_left enough, sub, ite_eq_right (mt fits.mp room), ite_eq_right room, Option.map_none]
    · have short : ¬ outside last ds + ds.length * extra + (d.steps+extra) ≤ fuel := by omega
      rw [ite_eq_right enough, ite_eq_right short]

/-- A single statement covers both placements, with the offset charged
per cut and no knowledge of the cost of the interpolation. -/
theorem discover_cutoff {w : Schedule} (idx : w.cuts.map Cut.index = Loop.indices I)
    (sums : w.cuts.map Cut.acc = (Loop.indices I).map (Loop.subtotal I))
    (ok : check site I w.word extra w.last w.cuts = true) (fuel : ℕ) :
    discover site I extra fuel =
      if outside w.last w.cuts + w.cuts.length * extra ≤ fuel then some w else none := by
  obtain ⟨_, hc, _, _⟩ := clock_exists I I.n (hasseCover_at_most_n I)
  rw [discover, ← idx]
  rw [← idx] at sums
  exact discoverFrom_cutoff hc w.cuts sums (site := site) (extra := extra) (last := w.last)
    (y := w.word) (pc := some .header) (cells := Replay.initial Private (encodeInput I)) ok fuel

theorem search_cutoff {w : Schedule} (good : canonical I w = true) (fuel : ℕ) :
    search I fuel = if outside w.last w.cuts ≤ fuel then some w else none := by
  obtain ⟨⟨idx, sums⟩, runs⟩ := (canonical_iff I w).mp good
  simp only [both, Bool.and_eq_true] at runs
  have raw := discover_cutoff (w := w) idx sums runs.1 fuel
  rw [Nat.mul_zero, Nat.add_zero] at raw
  by_cases enough : outside w.last w.cuts ≤ fuel
  · simp [search, raw, enough, good]
  · simp [search, raw, enough]

/-- On every proper nonempty core the two searches return the same
unique schedule exactly at and above their respective thresholds. -/
theorem search_complete (I : Input) (pos : 0 < (Exec.core I).length)
    (lt : (Exec.core I).length < I.n) :
    ∃ w, canonical I w = true ∧ w.word = encodeCount (count I) ∧
      (∀ fuel, search I fuel = if outside w.last w.cuts ≤ fuel then some w else none) ∧
      ∀ fuel, discover adaptiveSite I (offset I) fuel =
        if outside w.last w.cuts + (Exec.candidates I).card * offset I ≤ fuel
        then some w else none := by
  obtain ⟨w, good, _⟩ := canonical_existsUnique I pos lt
  obtain ⟨⟨idx, sums⟩, runs⟩ := (canonical_iff I w).mp good
  have calls := calls_eq pos lt runs
  refine ⟨w, good, (both_cutoffs runs).1, search_cutoff good, ?_⟩
  simp only [both, Bool.and_eq_true] at runs
  intro fuel
  rw [← calls]
  exact discover_cutoff (w := w) idx sums runs.2 fuel

end HasseCounting.Stack.SampleSweep.Segment
