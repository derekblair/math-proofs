import HasseMachineDegree

/-! A live prefix has spent all its fuel and still has a control label.
Check this directly on the unmodified controllers with no cuts. -/
namespace HasseCounting.Stack
open HasseVertexCoverFPT

theorem Replay.halt_or_live {K L : Type} [DecidableEq K] (p : Program K L)
    (n : ℕ) (pc : Option L) (s : Replay.Cells K) :
    (Replay.run p n pc s).2.1 = none ∨
      ((Replay.run p n pc s).1 == 0 && (Replay.run p n pc s).2.1.isSome) = true := by
  induction n generalizing pc s with
  | zero =>
    cases pc with
    | none => exact Or.inl rfl
    | some _ => exact Or.inr rfl
  | succ n ih =>
    cases pc with
    | none => exact Or.inl rfl
    | some i =>
      exact ih (Replay.issue (p i) s).1 (Replay.issue (p i) s).2

namespace SampleSweep
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def stillRunning {L : Type} (p : Program Bus (Label L)) (I : Input) (fuel : ℕ) : Bool :=
  let r := Replay.run p fuel (some .header) (Replay.initial Private (encodeInput I))
  r.1 == 0 && r.2.1.isSome

theorem stillRunning_iff {L : Type} {p : Program Bus (Label L)} {I : Input}
    {y : List Bool} {t : ℕ}
    (tr : Trace p (some .header) (slots (encodeInput I) [] [] []) none (slots [] [] [] y) t)
    (fuel : ℕ) : stillRunning p I fuel = true ↔ fuel < t := by
  simp only [stillRunning]
  constructor
  · intro live
    by_contra! enough
    obtain ⟨_, _, eq⟩ := Replay.follow tr (Replay.initial Private (encodeInput I))
      (Replay.initial_eq _) (fuel-t)
    rw [Nat.sub_add_cancel enough, Replay.run_none] at eq
    rw [eq] at live
    simp at live
  · intro lt
    rcases Replay.halt_or_live p fuel (some .header) (Replay.initial Private (encodeInput I))
      with stop | live
    · have part := (Replay.run_trace p fuel (some .header)
        (Replay.initial Private (encodeInput I))).2
      rw [Replay.initial_eq, stop] at part
      have same := part.same_end tr
      rw [same] at part
      have eq := (Replay.halt_unique part tr).1
      omega
    · exact live

/-- Translate the entire live/halted boundary, including a budget
landing exactly on the halt. This does not equate intermediate labels. -/
theorem proper_live (I : Input) (pos : 0 < (Exec.core I).length)
    (lt : (Exec.core I).length < I.n) (fuel : ℕ) :
    stillRunning pairedCode I fuel = true ↔
      stillRunning adaptiveCode I (fuel + (Exec.candidates I).card * Segment.offset I) = true := by
  obtain ⟨_, _, a, b⟩ := proper_traces I pos lt
  rw [stillRunning_iff a, stillRunning_iff b]
  omega

namespace Segment

/-- Spend the entire ordinary budget on the uncut code. Even with
every rejected trial and cleanup included, neither program has halted. -/
theorem outside_live {I : Input} (pos : 0 < (Exec.core I).length)
    (lt : (Exec.core I).length < I.n) {y : List Bool} {last : ℕ} {ds : List Cut}
    (ok : both I y last ds = true) :
    stillRunning pairedCode I (outside last ds) = true ∧
    stillRunning adaptiveCode I (outside last ds + ds.length * offset I) = true := by
  obtain ⟨t, lo, _, a, b⟩ := both_traces ok I.n (hasseCover_at_most_n I)
  have positive : 0 < ds.length * callFloor I := by
    rw [calls_eq pos lt ok]
    exact (pow_pos (Nat.succ_pos _) 4).trans_le (visits_quartic I)
  rw [stillRunning_iff a, stillRunning_iff b]
  omega

end Segment
end SampleSweep
end HasseCounting.Stack
