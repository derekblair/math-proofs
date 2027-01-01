import HasseCallClock
import HasseFlowCheckpoint

/-! Resume either unmodified controller inside any interpolation call.
The local simulation needs no literal clock. Elapsed times of earlier
calls enter only the proof comparing it with replay from the header. -/
namespace HasseCounting.Stack

namespace Replay
variable {K L : Type} [DecidableEq K] {P : Program K L} {p : Flow K}

/-- Reject a checkpoint that spent the standalone halt. A checkpoint
at the exit itself instead starts the caller's next instruction. -/
def resume (site : Site P p) (r : ℕ × Option (Option p.Lbl) × Cells K) (fuel : ℕ) :
    Option (ℕ × Option L × Store K) :=
  if r.2.1.isSome then some (view P fuel (r.2.1.map site.relocate) r.2.2) else none

theorem resume_eq (site : Site P p) {pc : Option L} {v w : Cells K}
    {s t : Store K} {entry n : ℕ} (start : store w = s)
    (first : Trace P pc (store v) (some site.beginAt) s entry)
    (call : Runs p s t n) (elapsed fuel : ℕ) :
    resume site (checkpoint p w elapsed) fuel =
      if elapsed ≤ n then some (view P (fuel + (elapsed + entry)) pc v) else none := by
  unfold resume
  have live := checkpoint_live call start elapsed
  by_cases h : elapsed ≤ n
  · rw [ite_eq_left (live.mpr h), ite_eq_left h]
    have localRun := checkpoint_trace site w elapsed (live.mpr h)
    rw [start] at localRun
    rw [view_append (first.append localRun) fuel]
  · rw [ite_eq_right (mt live.mp h), ite_eq_right h]

end Replay

namespace SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

variable {L : Type} {P : Program Bus (Label L)} {site : Site P pairedInterpolation}
variable {I : Input} {y : List Bool} {extra last : ℕ}

/-- Previous ordinary distances and full calls, then the distance to
the selected call. The current dispatch has already taken place. -/
def entryTime (I : Input) (extra : ℕ) (prior : List Cut) (d : Cut) : ℕ :=
  outside d.steps prior + (prior.map (literalCost I)).sum + (prior.length+1)*extra

private theorem replay_entry (prior : List Cut) (d : Cut) (rest : List Cut)
    (pc : Option (Label L)) (v : Replay.Cells Bus)
    (ok : replay site I y extra last (prior ++ d :: rest) pc v = true) :
    Valid I d ∧ Trace P pc (Replay.store v) (some site.beginAt) (before I d)
      (entryTime I extra prior d) := by
  induction prior generalizing pc v with
  | nil =>
    simp only [List.nil_append, replay, Bool.and_eq_true, atCall_iff] at ok
    obtain ⟨⟨⟨⟨used, label⟩, valid⟩, start⟩, _⟩ := ok
    have tr := (Replay.run_trace P (d.steps+extra) pc v).2
    rw [used, Nat.sub_zero, label, start] at tr
    exact ⟨valid, by simpa [entryTime, outside, Site.beginAt] using tr⟩
  | cons e prior ih =>
    simp only [List.cons_append, replay, Bool.and_eq_true, atCall_iff] at ok
    obtain ⟨⟨⟨⟨used, label⟩, valid⟩, start⟩, tail⟩ := ok
    have first := (Replay.run_trace P (e.steps+extra) pc v).2
    rw [used, Nat.sub_zero, label, start] at first
    have middle := (literalCost_clock I e valid).trace site.placed
    obtain ⟨good, suffix⟩ := ih _ _ tail
    rw [Replay.store_write, start] at suffix
    have total := (first.append middle).append suffix
    refine ⟨good, ?_⟩
    rw [show entryTime I extra (e :: prior) d =
      entryTime I extra prior d + (literalCost I e + (e.steps+extra)) by
        simp only [entryTime, outside, List.map_cons, List.sum_cons, List.length_cons]
        ring]
    exact total

theorem checked_entry (prior : List Cut) (d : Cut) (rest : List Cut)
    (ok : check site I y extra last (prior ++ d :: rest) = true) :
    Valid I d ∧ Trace P (some .header) (slots (encodeInput I) [] [] [])
      (some site.beginAt) (before I d) (entryTime I extra prior d) := by
  unfold check at ok
  have h := replay_entry prior d rest _ _ ok
  rwa [Replay.initial_eq] at h

/-- A numeric index selects a call in visit order. No earlier literal
duration, expected output, fuel bound or proposed cut is an input. -/
def resumeNth (site : Site P pairedInterpolation) (I : Input) (i elapsed fuel : ℕ) :
    Option (ℕ × Option (Label L) × Store Bus) :=
  match (automatic I).result.cuts.drop i with
  | [] => none
  | d :: _ =>
    Replay.resume site (Replay.checkpoint pairedInterpolation (callCells I d) elapsed) fuel

/-- The specification may require more than 2^2422 steps just to
reach the selected call. The observer avoids this expense. -/
def fromHeader (P : Program Bus (Label L)) (I : Input) (extra : ℕ) (prior : List Cut)
    (d : Cut) (elapsed fuel : ℕ) : Option (ℕ × Option (Label L) × Store Bus) :=
  if elapsed ≤ literalCost I d then
    some (Replay.view P (fuel + (elapsed + entryTime I extra prior d)) (some .header)
      (Replay.initial Private (encodeInput I)))
  else none

private theorem resume_checked (prior : List Cut) (d : Cut) (rest : List Cut)
    (ok : check site I y extra last (prior ++ d :: rest) = true)
    (elapsed fuel : ℕ) :
    Replay.resume site (Replay.checkpoint pairedInterpolation (callCells I d) elapsed) fuel =
      fromHeader P I extra prior d elapsed fuel := by
  obtain ⟨valid, first⟩ := checked_entry prior d rest ok
  rw [← Replay.initial_eq (K := Private)] at first
  exact Replay.resume_eq site (callCells_eq I d) first (literalCost_clock I d valid) elapsed fuel

/-- This holds for every local time and every subsequent fuel supply,
including zero, the exact remaining time to halt and arbitrary surplus.
An overrun of the standalone exit is rejected by both observers. -/
theorem resume_both (I : Input) (pos : 0 < (Exec.core I).length)
    (lt : (Exec.core I).length < I.n) (i : ℕ) (d : Cut) (rest : List Cut)
    (atIndex : (automatic I).result.cuts.drop i = d :: rest) (elapsed fuel : ℕ) :
    let prior := (automatic I).result.cuts.take i
    Valid I d ∧ 2^2422 ≤ literalCost I d ∧
    resumeNth pairedSite I i elapsed fuel = fromHeader pairedCode I 0 prior d elapsed fuel ∧
    resumeNth adaptiveSite I i elapsed fuel =
      fromHeader adaptiveCode I (offset I) prior d elapsed fuel := by
  have ok := ((canonical_iff I _).mp (automatic_proper I pos lt).1).2
  let prior := (automatic I).result.cuts.take i
  have split : (automatic I).result.cuts = prior ++ d :: rest := by
    rw [← atIndex]
    exact (List.take_append_drop i _).symm
  rw [split] at ok
  simp only [both, Bool.and_eq_true] at ok
  have valid := (checked_entry prior d rest ok.1).1
  obtain ⟨cost, hc, lo, _⟩ := clock_exists I I.n (hasseCover_at_most_n I)
  have lower := (proper_callFloor I pos lt).trans (lo d)
  rw [← literalCost_eq hc valid] at lower
  simp only [resumeNth, atIndex]
  exact ⟨valid, lower, resume_checked prior d rest ok.1 elapsed fuel,
    resume_checked prior d rest ok.2 elapsed fuel⟩

/-- Throughout the common lower bound, availability depends only on
the branch and the visit index. A halted caller is still a successful
observation. Missing calls and expired checkpoints are rejected. -/
theorem resume_available (site : Site P pairedInterpolation) (I : Input)
    (i elapsed fuel : ℕ) (small : elapsed ≤ 2^2422) :
    (resumeNth site I i elapsed fuel).isSome = true ↔
      0 < (Exec.core I).length ∧ (Exec.core I).length < I.n ∧ i < (Exec.candidates I).card := by
  have size := (automatic_spec I).2.2
  have len : ((automatic I).result.cuts.drop i).length =
      (automatic I).result.cuts.length - i := by rw [List.length_drop]
  cases atIndex : (automatic I).result.cuts.drop i with
  | nil =>
    rw [atIndex, List.length_nil] at len
    have miss : ¬ (0 < (Exec.core I).length ∧ (Exec.core I).length < I.n ∧
        i < (Exec.candidates I).card) := by
      rintro ⟨pos, lt, index⟩
      rw [ite_eq_left (And.intro pos lt)] at size
      omega
    rw [resumeNth, atIndex]
    exact iff_of_false Bool.false_ne_true miss
  | cons d rest =>
    rw [atIndex, List.length_cons] at len
    have proper : 0 < (Exec.core I).length ∧ (Exec.core I).length < I.n := by
      by_contra bad
      rw [ite_eq_right bad] at size
      omega
    rw [ite_eq_left proper] at size
    obtain ⟨valid, bound, _, _⟩ := resume_both I proper.1 proper.2 i d rest atIndex elapsed fuel
    have live := (Replay.checkpoint_live (literalCost_clock I d valid) (callCells_eq I d)
      elapsed).mpr (small.trans bound)
    simp only [resumeNth, atIndex, Replay.resume, ite_eq_left live]
    exact iff_of_true rfl ⟨proper.1, proper.2, by omega⟩

end SampleSweep.Segment
end HasseCounting.Stack
