import HasseCallCheckpoint

/-! The remaining halt time at a checkpoint. Only the dispatches of
strictly later calls contribute to the difference. At the last return
both suffixes are executable without running any interpolation. -/
namespace HasseCounting.Stack

namespace Replay
variable {K L : Type} [DecidableEq K]

theorem view_halt_iff {P : Program (Port K) L} {pc : Option L}
    {v : Cells (Port K)} {n : ℕ} {y : List Bool}
    (halt : Trace P pc (store v) none (slots [] [] [] y) n) (fuel spare : ℕ)
    (word : List Bool) :
    view P fuel pc v = (spare, none, slots [] [] [] word) ↔
      n + spare = fuel ∧ word = y := by
  have b := halt_boundary halt fuel
  by_cases enough : n ≤ fuel
  · obtain ⟨u, finish, eq⟩ := b.1 enough
    unfold view
    rw [eq]
    change (fuel-n, (none : Option L), (store u)) = (spare, none, slots [] [] [] word) ↔ _
    rw [finish]
    constructor
    · intro same
      have time : fuel-n = spare := congrArg Prod.fst same
      have out : y = word := congrArg (fun r => r.2.2 .output) same
      exact ⟨by omega, out.symm⟩
    · rintro ⟨time, rfl⟩
      rw [show fuel-n = spare by omega]
  · constructor
    · intro same
      exact (b.2 enough (congrArg (fun r => r.2.1) same)).elim
    · intro h
      omega

/-- At the exact return a standalone checkpoint and an independent
serialization of the returned store have the same continuation. -/
theorem checkpoint_return {P : Program K L} {p : Flow K} (site : Site P p)
    {v w : Cells K} {s t : Store K} {n : ℕ} (runFlow : Runs p s t n)
    (start : store v = s) (finish : store w = t) (fuel : ℕ) :
    resume site (checkpoint p v n) fuel = some (view P fuel (some site.next) w) := by
  have placed : Placed (standalone p) p some none := fun _ => rfl
  obtain ⟨u, hu, eq⟩ := follow (runFlow.trace placed) v start 0
  rw [Nat.zero_add, run] at eq
  rw [checkpoint, eq]
  change some (view P fuel (some site.next) u) = _
  rw [view_eq P fuel (some site.next) (hu.trans finish.symm)]

end Replay

namespace SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

variable {L : Type} {P : Program Bus (Label L)} {site : Site P pairedInterpolation}
variable {I : Input} {y : List Bool} {extra last : ℕ}

def remaining (I : Input) (last : ℕ) (d : Cut) (rest : List Cut) (elapsed : ℕ) :=
  (literalCost I d - elapsed) + outside last rest + (rest.map (literalCost I)).sum

private theorem header_halt (prior : List Cut) (d : Cut) (rest : List Cut)
    (ok : check site I y extra last (prior ++ d :: rest) = true)
    {elapsed : ℕ} (live : elapsed ≤ literalCost I d) (fuel spare : ℕ) (word : List Bool) :
    fromHeader P I extra prior d elapsed fuel =
      some (spare, none, slots [] [] [] word) ↔
    remaining I last d rest elapsed + rest.length * extra + spare = fuel ∧ word = y := by
  have tr := check_trace site I y extra last _ (literalCost_clock I) ok
  rw [← Replay.initial_eq (K := Private)] at tr
  rw [fromHeader, ite_eq_left live, Option.some.injEq, Replay.view_halt_iff tr]
  refine and_congr ?_ Iff.rfl
  have splitTime : outside last (prior ++ d :: rest) +
      ((prior ++ d :: rest).map (literalCost I)).sum + (prior ++ d :: rest).length * extra =
      entryTime I extra prior d + literalCost I d + outside last rest +
        (rest.map (literalCost I)).sum + rest.length * extra := by
    simp only [entryTime, outside, List.map_append, List.sum_append,
      List.length_append, List.map_cons, List.sum_cons, List.length_cons]
    ring
  rw [splitTime, remaining]
  omega

/-- The two sharp thresholds measure fuel *after* the selected
checkpoint. The answer and the surplus fuel are both determined. -/
theorem resume_halt (I : Input) (pos : 0 < (Exec.core I).length)
    (lt : (Exec.core I).length < I.n) (i : ℕ) (d : Cut) (rest : List Cut)
    (atIndex : (automatic I).result.cuts.drop i = d :: rest)
    {elapsed : ℕ} (live : elapsed ≤ literalCost I d) (fuel spare : ℕ) (word : List Bool) :
    let t := remaining I (automatic I).result.last d rest elapsed
    (resumeNth pairedSite I i elapsed fuel = some (spare, none, slots [] [] [] word) ↔
      t + spare = fuel ∧ word = encodeCount (count I)) ∧
    (resumeNth adaptiveSite I i elapsed fuel = some (spare, none, slots [] [] [] word) ↔
      t + rest.length * offset I + spare = fuel ∧ word = encodeCount (count I)) := by
  have ok := ((canonical_iff I _).mp (automatic_proper I pos lt).1).2
  let prior := (automatic I).result.cuts.take i
  have split : (automatic I).result.cuts = prior ++ d :: rest := by
    rw [← atIndex]
    exact (List.take_append_drop i _).symm
  rw [split, (automatic_spec I).1] at ok
  simp only [both, Bool.and_eq_true] at ok
  obtain ⟨_, _, a, b⟩ := resume_both I pos lt i d rest atIndex elapsed fuel
  have left := header_halt prior d rest ok.1 live fuel spare word
  rw [Nat.mul_zero, Nat.add_zero] at left
  dsimp only
  rw [a, b]
  exact ⟨left, header_halt prior d rest ok.2 live fuel spare word⟩

/-- Resume at the compiled continuation using only the input and the
selected cut. Computing the word by convolution costs no replay fuel. -/
def exitView (site : Site P pairedInterpolation) (I : Input) (d : Cut) (fuel : ℕ) :=
  Replay.view P fuel (some site.next)
    (Replay.write (.work .out) (resultWord I d) (callCells I d))

theorem resume_return (site : Site P pairedInterpolation) (I : Input)
    (i : ℕ) (d : Cut) (rest : List Cut) (atIndex : (automatic I).result.cuts.drop i = d :: rest)
    (valid : Valid I d) (fuel : ℕ) :
    resumeNth site I i (literalCost I d) fuel = some (exitView site I d fuel) := by
  simp only [resumeNth, atIndex]
  unfold exitView
  apply Replay.checkpoint_return site (literalCost_clock I d valid) (callCells_eq I d)
  rw [Replay.store_write, callCells_eq, afterCall]

/-- The observation at the next entry can be reproduced from the
preceding return. Keep the additional fuel arbitrary, so the equality
includes the actual control label even halfway through a later call. -/
theorem next_entry (prior : List Cut) (d e : Cut) (rest : List Cut)
    (ok : check site I y extra last (prior ++ d :: e :: rest) = true) (fuel : ℕ) :
    exitView site I d (fuel + (e.steps+extra)) =
      Replay.view P fuel (some site.beginAt) (callCells I e) := by
  obtain ⟨valid, first⟩ := checked_entry prior d (e :: rest) ok
  have second := (checked_entry (site := site) (I := I) (extra := extra) (last := last)
    (y := y) (prior ++ [d]) e rest (by simpa only [List.append_assoc,
      List.singleton_append] using ok)).2
  have back := first.append ((literalCost_clock I d valid).trace site.placed)
  have cells : Replay.store (Replay.write (.work .out) (resultWord I d) (callCells I d)) =
      afterCall I d := by rw [Replay.store_write, callCells_eq, afterCall]
  rw [← Replay.initial_eq (K := Private), ← cells] at back
  rw [← Replay.initial_eq (K := Private), ← callCells_eq I e] at second
  have fromBack := Replay.view_append back (fuel + (e.steps+extra))
  have time : fuel + (e.steps+extra) + (literalCost I d + entryTime I extra prior d) =
      fuel + entryTime I extra (prior ++ [d]) e := by
    simp only [entryTime, outside, List.map_append, List.sum_append, List.length_append,
      List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    ring
  rw [time] at fromBack
  exact fromBack.symm.trans (Replay.view_append second fuel)

theorem adjacent_returns (I : Input) (pos : 0 < (Exec.core I).length)
    (lt : (Exec.core I).length < I.n) (i : ℕ) (d e : Cut) (rest : List Cut)
    (atIndex : (automatic I).result.cuts.drop i = d :: e :: rest) (fuel : ℕ) :
    exitView pairedSite I d (fuel + e.steps) =
      Replay.view pairedCode fuel (some pairedSite.beginAt) (callCells I e) ∧
    exitView adaptiveSite I d (fuel + (e.steps+offset I)) =
      Replay.view adaptiveCode fuel (some adaptiveSite.beginAt) (callCells I e) := by
  have ok := ((canonical_iff I _).mp (automatic_proper I pos lt).1).2
  let prior := (automatic I).result.cuts.take i
  have split : (automatic I).result.cuts = prior ++ d :: e :: rest := by
    rw [← atIndex]
    exact (List.take_append_drop i _).symm
  rw [split] at ok
  simp only [both, Bool.and_eq_true] at ok
  exact ⟨next_entry prior d e rest ok.1 fuel, next_entry prior d e rest ok.2 fuel⟩

/-- No later call remains. Replay from the last reconstructed return
must halt at the ordinary final distance on both controllers. -/
theorem last_return (I : Input) (pos : 0 < (Exec.core I).length)
    (lt : (Exec.core I).length < I.n) (i : ℕ) (d : Cut)
    (atIndex : (automatic I).result.cuts.drop i = [d]) (fuel spare : ℕ) (word : List Bool) :
    (exitView pairedSite I d fuel = (spare, none, slots [] [] [] word) ↔
      (automatic I).result.last + spare = fuel ∧ word = encodeCount (count I)) ∧
    (exitView adaptiveSite I d fuel = (spare, none, slots [] [] [] word) ↔
      (automatic I).result.last + spare = fuel ∧ word = encodeCount (count I)) := by
  have valid := (resume_both I pos lt i d [] atIndex 0 0).1
  have h := resume_halt I pos lt i d [] atIndex (elapsed := literalCost I d) le_rfl
    fuel spare word
  rw [resume_return pairedSite I i d [] atIndex valid,
    resume_return adaptiveSite I i d [] atIndex valid] at h
  simpa [remaining, outside] using h

end SampleSweep.Segment
end HasseCounting.Stack
