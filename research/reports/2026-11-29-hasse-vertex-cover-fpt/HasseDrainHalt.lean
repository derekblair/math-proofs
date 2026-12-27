import HasseDrainReplay

/-! Restart the compiled controller inside its last interpolation.
The schedule locates the visit, but the output comes from the original
instructions, including factorials, accumulation, readout and halt. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

variable {L : Type} {P : Program Bus (Label L)} {site : Site P pairedInterpolation}
variable {I : Input} {y : List Bool} {extra last ticks r : ℕ}

private theorem resume_drain (site : Site P pairedInterpolation) (I : Input) (i : ℕ)
    (d : Cut) (atIndex : (automatic I).result.cuts.drop i = [d]) (valid : Valid I d)
    (hr : r ≤ (Reader.retained I).length) (fuel : ℕ) :
    resumeNth site I i (literalCost I d - (r+1)) fuel = some (drainView site I d r fuel) := by
  have start : Trace P (some site.beginAt) (Replay.store (callCells I d))
      (some site.beginAt) (before I d) 0 := by
    rw [callCells_eq]
    exact .refl
  simp only [resumeNth, atIndex]
  rw [Replay.resume_eq site (callCells_eq I d) start (literalCost_clock I d valid),
    ite_eq_left (Nat.sub_le _ _), Nat.add_zero, drain_view site I d valid hr]

/-- Local fuel starts inside the last call. Neither the statement nor
the executable suffix requires a numerical clock for the prefix. -/
theorem drain_halt (I : Input) (pos : 0 < (Exec.core I).length)
    (lt : (Exec.core I).length < I.n) (i : ℕ) (d : Cut)
    (atIndex : (automatic I).result.cuts.drop i = [d])
    (hr : r ≤ (Reader.retained I).length) (fuel spare : ℕ) (word : List Bool) :
    (drainView pairedSite I d r fuel = (spare, none, slots [] [] [] word) ↔
      r+1+(automatic I).result.last + spare = fuel ∧ word = encodeCount (count I)) ∧
    (drainView adaptiveSite I d r fuel = (spare, none, slots [] [] [] word) ↔
      r+1+(automatic I).result.last + spare = fuel ∧ word = encodeCount (count I)) := by
  have valid := (resume_both I pos lt i d [] atIndex 0 0).1
  have bound := (interpolation_drain I d valid).bound
  have diff : literalCost I d - (literalCost I d - (r+1)) = r+1 := by omega
  have h := resume_halt I pos lt i d [] atIndex (elapsed := literalCost I d - (r+1))
    (Nat.sub_le _ _) fuel spare word
  rw [resume_drain pairedSite I i d atIndex valid hr,
    resume_drain adaptiveSite I i d atIndex valid hr] at h
  simpa only [remaining, diff, outside, List.map_nil, List.sum_nil, List.length_nil,
    Nat.zero_mul, Nat.add_zero, Option.some.injEq] using h

/-- Global time of the checkpoint, measured from the input header.
This uses the actual last distance, also when there were earlier calls. -/
theorem drain_header (prior : List Cut) (d : Cut)
    (ok : check site I y extra last (prior ++ [d]) = true)
    (live : Reaches (literal P I)) (cost : (doubling (literal P I) live).result.last = ticks)
    (hr : r ≤ (Reader.retained I).length) (fuel : ℕ) :
    Replay.view P (fuel + (ticks - (r+1+last))) (some .header)
        (Replay.initial Private (encodeInput I)) = drainView site I d r fuel := by
  obtain ⟨valid, enter⟩ := checked_entry prior d [] ok
  have whole := check_trace site I y extra last _ (literalCost_clock I) ok
  have total : outside last (prior ++ [d]) + ((prior ++ [d]).map (literalCost I)).sum +
      (prior ++ [d]).length * extra = ticks :=
    (congrArg Schedule.last (doubling_spec live (literal_cutoff whole)).1).symm.trans cost
  have price : entryTime I extra prior d + literalCost I d + last = ticks := by
    refine Eq.trans ?_ total
    simp only [entryTime, outside, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, List.length_append, List.length_cons,
      List.length_nil]
    ring
  have h := interpolation_drain I d valid
  have bound := h.bound
  have tr := enter.append (h.reach site.placed r hr)
  rw [← Replay.initial_eq (K := Private), ← drainCells_eq I d r] at tr
  rw [show ticks - (r+1+last) = literalCost I d - (r+1) + entryTime I extra prior d by omega]
  exact Replay.view_append tr fuel

/-- The same halted-store check as finishSearch. The budget here
includes the prefix, so surplus fuel determines the full duration. -/
def readSchedule (fuel : ℕ) (v : ℕ × Option (Label L) × Store Bus) : Option Schedule :=
  let word := v.2.2 .output
  if v.2.1.isNone && decide (∀ x, v.2.2 x = slots [] [] [] word x) then
    some ⟨word, fuel-v.1, []⟩
  else none

theorem read_header (P : Program Bus (Label L)) (I : Input) (fuel : ℕ) :
    readSchedule fuel (Replay.view P fuel (some .header)
      (Replay.initial Private (encodeInput I))) = literal P I fuel := rfl

/-- The schedule supplies the last tuple and its incoming
subtotal. The supplied time is a full clock, never the return value. -/
def drainScheduled (site : Site P pairedInterpolation) (I : Input) (w : Schedule) (ticks r fuel : ℕ) :
    Option Schedule :=
  match w.cuts.reverse with
  | [] => literal P I fuel
  | d :: _ =>
    let elapsed := ticks - (r+1+w.last)
    if elapsed ≤ fuel then readSchedule fuel (drainView site I d r (fuel-elapsed))
    else none

theorem drain_scheduled (w : Schedule)
    (ok : check site I w.word extra w.last w.cuts = true)
    (live : Reaches (literal P I)) (cost : (doubling (literal P I) live).result.last = ticks)
    (hr : r ≤ (Reader.retained I).length) (fuel : ℕ) :
    drainScheduled site I w ticks r fuel = literal P I fuel := by
  cases rev : w.cuts.reverse with
  | nil => simp only [drainScheduled, rev]
  | cons d ds =>
    have split : w.cuts = ds.reverse ++ [d] := by
      rw [← List.reverse_reverse w.cuts, rev, List.reverse_cons]
    rw [split] at ok
    simp only [drainScheduled, rev]
    split
    · rename_i enough
      rw [← drain_header ds.reverse d ok live cost hr, Nat.sub_add_cancel enough, read_header]
    · rename_i short
      have whole := check_trace site I _ _ _ _ (literalCost_clock I) ok
      have time : outside w.last (ds.reverse ++ [d]) +
          ((ds.reverse ++ [d]).map (literalCost I)).sum +
          (ds.reverse ++ [d]).length * extra = ticks :=
        (congrArg Schedule.last (doubling_spec live (literal_cutoff whole)).1).symm.trans cost
      rw [literal_cutoff whole, time, ite_eq_right (by omega : ¬ ticks ≤ fuel)]

def drainLiteral (site : Site P pairedInterpolation) (I : Input) (ticks r fuel : ℕ) :=
  drainScheduled site I (automatic I).result ticks r fuel

theorem drain_literal
    (ok : check site I (automatic I).result.word extra (automatic I).result.last
      (automatic I).result.cuts = true)
    (live : Reaches (literal P I)) (cost : (doubling (literal P I) live).result.last = ticks)
    (hr : r ≤ (Reader.retained I).length) (fuel : ℕ) :
    drainLiteral site I ticks r fuel = literal P I fuel :=
  drain_scheduled (automatic I).result ok live cost hr fuel

/-- Both observers agree with literal execution at every budget, even
between the checkpoint and the return or one tick before the halt. -/
theorem drain_both (I : Input) (pos : 0 < (Exec.core I).length)
    (lt : (Exec.core I).length < I.n) {p a : ℕ}
    (left : (pairedLiteral I).result.last = p) (right : (adaptiveLiteral I).result.last = a)
    (hr : r ≤ (Reader.retained I).length) (fuel : ℕ) :
    drainLiteral pairedSite I p r fuel = literal pairedCode I fuel ∧
    drainLiteral adaptiveSite I a r fuel = literal adaptiveCode I fuel := by
  have ok := ((canonical_iff I _).mp (automatic_proper I pos lt).1).2
  simp only [both, Bool.and_eq_true] at ok
  exact ⟨drain_literal ok.1 (paired_reaches I) left hr fuel,
    drain_literal ok.2 (adaptive_reaches I) right hr fuel⟩

end HasseCounting.Stack.SampleSweep.Segment
