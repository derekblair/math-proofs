import HasseAutomaticReplay
import HasseReplayBarrier

/-! The literal clocks are executable natural numbers. Identify them
with the least TM2 budgets. The accelerated record separates both
literal clocks into measured distances and original call durations. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 3000

theorem pairedLiteral_spec (I : Input) :
    (pairedLiteral I).result.word = encodeCount (count I) ∧
    (pairedLiteral I).result.cuts = [] ∧
    FirstBudget (pairedLiteral I) (pairedLiteral I).result.last ∧
    ∀ fuel word, Nonempty (Turing.TM2OutputsInTime pairedMachine.tm
      (encodeInput I) (some word) fuel) ↔
        (pairedLiteral I).result.last ≤ fuel ∧ word = encodeCount (count I) := by
  obtain ⟨t, tr, _⟩ := pairedTrace_bounds I
  obtain ⟨eq, first⟩ := doubling_spec (paired_reaches I) (literal_cutoff tr)
  change (pairedLiteral I).result = ⟨encodeCount (count I), t, []⟩ at eq
  rw [eq]
  refine ⟨rfl, rfl, first, ?_⟩
  intro fuel word
  exact (Replay.machine_iff (controllerEntry pairedInterpolation) pairedBody.body
    (encodeInput I) word fuel).trans (Replay.cutoff tr fuel word)

theorem adaptiveLiteral_spec (I : Input) :
    (adaptiveLiteral I).result.word = encodeCount (count I) ∧
    (adaptiveLiteral I).result.cuts = [] ∧
    FirstBudget (adaptiveLiteral I) (adaptiveLiteral I).result.last ∧
    ∀ fuel word, Nonempty (Turing.TM2OutputsInTime adaptiveMachine.tm
      (encodeInput I) (some word) fuel) ↔
        (adaptiveLiteral I).result.last ≤ fuel ∧ word = encodeCount (count I) := by
  obtain ⟨t, tr, _⟩ := adaptiveTrace I
  obtain ⟨eq, first⟩ := doubling_spec (adaptive_reaches I) (literal_cutoff tr)
  change (adaptiveLiteral I).result = ⟨encodeCount (count I), t, []⟩ at eq
  rw [eq]
  refine ⟨rfl, rfl, first, ?_⟩
  intro fuel word
  exact (Replay.machine_iff (controllerEntry adaptiveInterpolation) adaptiveBody.body
    (encodeInput I) word fuel).trans (Replay.cutoff tr fuel word)

/-- No input size, cover, answer or fuel hypothesis. The reported
level is minimal for the transitions outside the cuts. -/
theorem automatic_spec (I : Input) :
    (automatic I).result.word = encodeCount (count I) ∧
    FirstBudget (automatic I) (outside (automatic I).result.last (automatic I).result.cuts) ∧
    (automatic I).result.cuts.length =
      if 0 < (Exec.core I).length ∧ (Exec.core I).length < I.n then (Exec.candidates I).card
      else 0 := by
  by_cases proper : 0 < (Exec.core I).length ∧ (Exec.core I).length < I.n
  · obtain ⟨ok, first⟩ := automatic_proper I proper.1 proper.2
    have runs := ((canonical_iff I _).mp ok).2
    rw [ite_eq_left proper]
    exact ⟨(both_cutoffs runs).1, first, calls_eq proper.1 proper.2 runs⟩
  · obtain ⟨word, cuts, first, _⟩ := adaptiveLiteral_spec I
    rw [automatic_shortcut I proper, cuts, ite_eq_right proper]
    exact ⟨word, by simpa [outside] using first, rfl⟩

/-- For any choice of valid call clocks, summing them gives exactly
the missing time in the unmodified runs. This equality does not
evaluate the missing summand. -/
theorem literal_times (I : Input) (pos : 0 < (Exec.core I).length)
    (lt : (Exec.core I).length < I.n) {cost : Cut → ℕ} (hc : Clock I cost) :
    (pairedLiteral I).result.last =
      outside (automatic I).result.last (automatic I).result.cuts +
        ((automatic I).result.cuts.map cost).sum ∧
    (adaptiveLiteral I).result.last =
      (pairedLiteral I).result.last + (Exec.candidates I).card * offset I := by
  have ok := (automatic_proper I pos lt).1
  have runs := ((canonical_iff I _).mp ok).2
  have calls := calls_eq pos lt runs
  simp only [both, Bool.and_eq_true] at runs
  have a := check_trace pairedSite I _ _ _ _ hc runs.1
  have b := check_trace adaptiveSite I _ _ _ _ hc runs.2
  rw [Nat.mul_zero, Nat.add_zero] at a
  have left := (doubling_spec (paired_reaches I) (literal_cutoff a)).1
  have right := (doubling_spec (adaptive_reaches I) (literal_cutoff b)).1
  have time : (pairedLiteral I).result.last =
      outside (automatic I).result.last (automatic I).result.cuts +
        ((automatic I).result.cuts.map cost).sum := congrArg Schedule.last left
  refine ⟨time, ?_⟩
  rw [time, ← calls]
  exact congrArg Schedule.last right

/-- The exact ordinary cutoff comes at least this far before the
literal one. In particular, doubling the literal budget must reach
an exponent above 2422 on both machines. -/
theorem literal_delay (I : Input) (pos : 0 < (Exec.core I).length)
    (lt : (Exec.core I).length < I.n) :
    outside (automatic I).result.last (automatic I).result.cuts +
        (Exec.candidates I).card * 2^2422 ≤ (pairedLiteral I).result.last ∧
    2422 < (pairedLiteral I).level ∧ 2422 < (adaptiveLiteral I).level := by
  have runs := ((canonical_iff I _).mp (automatic_proper I pos lt).1).2
  obtain ⟨_, floor, _, a, _⟩ := both_traces runs I.n (hasseCover_at_most_n I)
  rw [calls_eq pos lt runs] at floor
  have same := congrArg Schedule.last (doubling_spec (paired_reaches I) (literal_cutoff a)).1
  have delay : (Exec.candidates I).card * 2^2422 ≤ (Exec.candidates I).card * callFloor I :=
    Nat.mul_le_mul_left _ (proper_callFloor I pos lt)
  obtain ⟨t, strict, left, right⟩ := proper_traces I pos lt
  have lo : 2^2422 < t :=
    ((Nat.le_mul_of_pos_left _ (Loop.visits_pos I)).trans delay).trans_lt strict
  have p := (doubling_spec (paired_reaches I) (literal_cutoff left)).2
  have q := (doubling_spec (adaptive_reaches I) (literal_cutoff right)).2
  refine ⟨(Nat.add_le_add_left delay _).trans (floor.trans same.symm.le), ?_, ?_⟩
  · by_contra! small
    exact (not_le_of_gt lo) (p.1.trans (Nat.pow_le_pow_right (by decide) small))
  · by_contra! small
    exact (not_le_of_gt lo) ((Nat.le_add_right _ _).trans
      (q.1.trans (Nat.pow_le_pow_right (by decide) small)))

end HasseCounting.Stack.SampleSweep.Segment
