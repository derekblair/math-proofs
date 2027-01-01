import HasseEdgeOutputs
import HasseEdgePredictions

/-! Determine the first successful doubling attempts without knowing
the short inspection sum. The proof uses literal replay from the header.
Measuring the durations by running the controllers remains open. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

/-- With half the stated budget the program is still live. At the
full budget and above, the uncut observer returns the same duration
and word, and replay checks every stack in the halted store. -/
def PowerReplay {L : Type} (P : Program Bus (Label L)) (I : Input) (k c : ℕ) : Prop :=
  (∀ fuel ≤ 2^(k-1), stillRunning P I fuel = true) ∧
  ∃ t, ∀ fuel, 2^k ≤ fuel →
    literal P I fuel = some ⟨encodeCount c, t, []⟩ ∧
    Replay.accepts (Replay.run P fuel (some .header) (Replay.initial Private (encodeInput I)))
      (encodeCount c) = true

private theorem power_replay {L : Type} {P : Program Bus (Label L)} {I : Input}
    {t k c p : ℕ}
    (tr : Trace P (some .header) (slots (encodeInput I) [] [] []) none
      (slots [] [] [] (encodeCount c)) t)
    (reach : Reaches (literal P I))
    (cut : ∀ fuel, Replay.accepts (Replay.run P fuel (some .header)
      (Replay.initial Private (encodeInput I))) (encodeCount c) = true ↔ p ≤ fuel)
    (low : 2^(k-1) < p) (high : p ≤ 2^k) :
    (doubling (literal P I) reach).level = k ∧ PowerReplay P I k c := by
  have eq : t = p := le_antisymm
    ((Replay.cutoff tr p (encodeCount c)).mp ((cut p).mpr le_rfl)).1
    ((cut t).mp ((Replay.cutoff tr t (encodeCount c)).mpr ⟨le_rfl, rfl⟩))
  subst t
  have first := (doubling_spec reach (literal_cutoff tr)).2
  refine ⟨?_, fun fuel h => (stillRunning_iff tr fuel).mpr (h.trans_lt low), p, ?_⟩
  · apply le_antisymm
    · exact le_of_not_gt fun h => (not_le_of_gt (first.2 k h)) high
    · apply le_of_not_gt
      intro h
      have prev : (doubling (literal P I) reach).level ≤ k-1 := by omega
      exact (not_le_of_gt low) (first.1.trans (Nat.pow_le_pow_right (by decide) prev))
  · intro fuel h
    exact ⟨(literal_cutoff tr fuel).trans (ite_eq_left (high.trans h)),
      (cut fuel).mpr (high.trans h)⟩

def EdgeReplay (m k c : ℕ) : Prop :=
  let I := oneEdge m
  ((pairedLiteral I).level = k ∧ PowerReplay pairedCode I k c) ∧
  ((adaptiveLiteral I).level = k ∧ PowerReplay adaptiveCode I k c)

private theorem edge_replay {m p k c : ℕ} (h : EdgeBudgets m (edgeAdjusted p))
    (answer : (m+3).factorial / 2 = c)
    (low : 2^(k-1) < p - 189863551316776 + 1575950823675)
    (high : p - 189863551316776 + 505880214399675 + 11 ≤ 2^k) :
    EdgeReplay m k c := by
  have proper := oneEdge_proper m
  obtain ⟨_, _, a, b⟩ := proper_traces (oneEdge m) proper.1 proper.2
  have word : count (oneEdge m) = c := (oneEdge_count m).trans answer
  rw [word] at a b
  have bounds := edge_tail_bounds
  have lo : 2^(k-1) < edgeAdjusted p := by unfold edgeAdjusted; omega
  have hi : edgeAdjusted p + 11 ≤ 2^k := by unfold edgeAdjusted; omega
  refine ⟨power_replay a (paired_reaches _) ?_ lo ((Nat.le_add_right _ 11).trans hi),
    power_replay b (adaptive_reaches _) ?_ (lo.trans_le (Nat.le_add_right _ 11)) hi⟩
  · intro fuel
    exact (Replay.machine_iff (controllerEntry pairedInterpolation) pairedBody.body
      (encodeInput (oneEdge m)) (encodeCount c) fuel).symm.trans
        ((h fuel (encodeCount c)).1.trans (and_iff_left (congrArg encodeCount word.symm)))
  · intro fuel
    exact (Replay.machine_iff (controllerEntry adaptiveInterpolation) adaptiveBody.body
      (encodeInput (oneEdge m)) (encodeCount c) fuel).symm.trans
        ((h fuel (encodeCount c)).2.trans (and_iff_left (congrArg encodeCount word.symm)))

set_option exponentiation.threshold 3500 in
theorem edge_power_replays :
    EdgeReplay 0 2472 3 ∧ EdgeReplay 1 3468 12 ∧
    EdgeReplay 2 3470 60 ∧ EdgeReplay 3 3472 360 := by
  exact ⟨edge_replay edge_prediction_3 (by decide) (by decide) (by decide),
    edge_replay edge_prediction_4 (by decide) (by decide) (by decide),
    edge_replay edge_prediction_5 (by decide) (by decide) (by decide),
    edge_replay edge_prediction_6 (by decide) (by decide) (by decide)⟩

end HasseCounting.Stack.SampleSweep.Segment
