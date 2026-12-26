import HasseMachineCutoff
import HasseSegmentReplay

/-! Compare the two full clocks without evaluating their common
interpolation time. Successful checks suffice for a conclusion about
ordinary unaccelerated replay, including at insufficient fuel. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def offset (I : Input) := 3 * (Exec.core I).length + 5

def both (I : Input) (y : List Bool) (last : ℕ) (ds : List Cut) : Bool :=
  check pairedSite I y 0 last ds && check adaptiveSite I y (offset I) last ds

/-- The shared summand consists of actual flow durations. No
interpolation budget has been substituted for a duration. -/
theorem both_traces {I : Input} {y : List Bool} {last : ℕ} {ds : List Cut}
    (ok : both I y last ds = true) (k : ℕ) (hk : hasCoverAtMost I k) :
    ∃ t, outside last ds + ds.length * callFloor I ≤ t ∧
      t ≤ outside last ds + ds.length *
        ((Points.gridFactor k + pointFactor pairedPrograms k) * (I.n+1)^8) ∧
      Trace pairedCode (some .header) (slots (encodeInput I) [] [] []) none
        (slots [] [] [] y) t ∧
      Trace adaptiveCode (some .header) (slots (encodeInput I) [] [] []) none
        (slots [] [] [] y) (t + ds.length * offset I) := by
  obtain ⟨cost, hc, lo, le⟩ := clock_exists I k hk
  simp only [both, Bool.and_eq_true] at ok
  obtain ⟨left, right⟩ := ok
  have a := check_trace pairedSite I y 0 last ds hc left
  rw [Nat.mul_zero, Nat.add_zero] at a
  have b := check_trace adaptiveSite I y (offset I) last ds hc right
  have bounds (cs : List Cut) :
      cs.length * callFloor I ≤ (cs.map cost).sum ∧
      (cs.map cost).sum ≤ cs.length *
        ((Points.gridFactor k + pointFactor pairedPrograms k) * (I.n+1)^8) := by
    induction cs with
    | nil => simp
    | cons d cs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      rw [Nat.add_comm (cost d)]
      exact ⟨Nat.add_le_add ih.1 (lo d), Nat.add_le_add ih.2 (le d)⟩
  exact ⟨_, Nat.add_le_add_left (bounds ds).1 _, Nat.add_le_add_left (bounds ds).2 _, a, b⟩

/-- A single threshold for every cover bound. The second controller
takes exactly the dispatch offset per checked call in addition to t.
The header, final halt and all rejected orders occur in both clocks. -/
theorem both_cutoffs {I : Input} {y : List Bool} {last : ℕ} {ds : List Cut}
    (ok : both I y last ds = true) :
    y = encodeCount (count I) ∧ ∃ t, outside last ds + ds.length * callFloor I ≤ t ∧
      (∀ fuel word, Replay.accepts (Replay.run pairedCode fuel (some .header)
        (Replay.initial Private (encodeInput I))) word = true ↔ t ≤ fuel ∧ word = y) ∧
      (∀ fuel word, Replay.accepts (Replay.run adaptiveCode fuel (some .header)
        (Replay.initial Private (encodeInput I))) word = true ↔
          t + ds.length * offset I ≤ fuel ∧ word = y) ∧
      ∀ k, hasCoverAtMost I k →
        t ≤ pairedFactor k * 2 * ((encodeInput I).length+1)^4 ∧
        t + ds.length * offset I ≤ adaptiveFactor k * 2 * ((encodeInput I).length+1)^4 := by
  obtain ⟨t, lower, _, a, b⟩ := both_traces ok I.n (hasseCover_at_most_n I)
  obtain ⟨_, pa, pbound⟩ := pairedTrace_bounds I
  obtain ⟨_, ad, abound⟩ := adaptiveTrace I
  obtain ⟨tp, answer⟩ := Replay.halt_unique a pa
  have ta := (Replay.halt_unique b ad).1
  refine ⟨answer, t, lower, Replay.cutoff a, Replay.cutoff b, ?_⟩
  intro k hk
  exact ⟨tp.le.trans (pbound k hk).2.2,
    ta.le.trans (abound.trans (adaptiveBudget_bits I hk).2)⟩

/-- The same two cutoffs at the TM2 interface of the counting target.
In particular no smaller TM2 witness can evade the per-call floor. -/
theorem both_machines {I : Input} {y : List Bool} {last : ℕ} {ds : List Cut}
    (ok : both I y last ds = true) :
    y = encodeCount (count I) ∧ ∃ t, outside last ds + ds.length * callFloor I ≤ t ∧
      (∀ fuel word, Nonempty (Turing.TM2OutputsInTime pairedMachine.tm
        (encodeInput I) (some word) fuel) ↔ t ≤ fuel ∧ word = y) ∧
      (∀ fuel word, Nonempty (Turing.TM2OutputsInTime adaptiveMachine.tm
        (encodeInput I) (some word) fuel) ↔ t + ds.length * offset I ≤ fuel ∧ word = y) ∧
      ∀ k, hasCoverAtMost I k →
        t ≤ pairedFactor k * 2 * ((encodeInput I).length+1)^4 ∧
        t + ds.length * offset I ≤ adaptiveFactor k * 2 * ((encodeInput I).length+1)^4 := by
  obtain ⟨answer, t, low, left, right, high⟩ := both_cutoffs ok
  refine ⟨answer, t, low, ?_, ?_, high⟩
  · intro fuel word
    exact (Replay.machine_iff (controllerEntry pairedInterpolation) pairedBody.body
      (encodeInput I) word fuel).trans (left fuel word)
  · intro fuel word
    exact (Replay.machine_iff (controllerEntry adaptiveInterpolation) adaptiveBody.body
      (encodeInput I) word fuel).trans (right fuel word)

end HasseCounting.Stack.SampleSweep.Segment
