import HassePairedGuided

/-! Project the two-execution check to just one grouped run. This
retains the producer's actual packed file and the complete tally,
without constructing any views, transcript, probes or second file. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def solo (I : Input) (depth : ℕ) : Active :=
  runToHalt I depth Tally.visit Tally.start

private theorem projection {I : Input} (depth fuel : ℕ) (s : Active) (h : Aligned I s)
    (halt : (walk pairedCode pairedMatch depth Tally.visit (fun _ _ => false) fuel s).pc = none) :
    (sendPackets I depth s h (some s)).1 =
      walk pairedCode pairedMatch depth Tally.visit (fun _ _ => false) fuel s := by
  induction fuel generalizing s with
  | zero =>
    obtain ⟨j,v,a⟩ := s
    change j = none at halt
    subst j
    rw [sendPackets,walk]
  | succ fuel ih =>
    obtain ⟨j,v,a⟩ := s
    cases j with
    | none => rw [sendPackets,walk]
    | some l =>
      let y := offer pairedCode pairedMatch depth l v
      let next := Replay.Batch.deposit a y.2
      let x : Packet := (y.1,y.2.2.2)
      have path := (advance_ok pairedCode pairedMatch depth l v).1
      rw [← offer_eq] at path
      have valid : Aligned I next := h.deposit (r := y.2) path
      have step : acceptPacket pairedCode pairedMatch (some ⟨some l,v,a⟩) x = some next :=
        offer_accept pairedCode pairedMatch depth l v a
      have first : walk pairedCode pairedMatch depth Tally.visit (fun _ _ => false)
          (fuel+1) ⟨some l,v,a⟩ =
          walk pairedCode pairedMatch depth Tally.visit (fun _ _ => false) fuel next := by
        change walk pairedCode pairedMatch depth Tally.visit (fun _ _ => false) fuel
          (Replay.Batch.deposit a (advance pairedCode pairedMatch depth l v)) = _
        rw [← offer_eq]
      rw [first] at halt ⊢
      rw [sendPackets]
      change (sendPackets I depth next valid
        (acceptPacket pairedCode pairedMatch (some ⟨some l,v,a⟩) x)).1 = _
      rw [step]
      exact ih next valid halt

/-- Equality here includes every bin and the order of the packed file.
The mathematical clock is used only to justify the projection. -/
theorem solo_pair (I : Input) (depth : ℕ) :
    guidedPair I depth = (solo I depth,some (solo I depth)) := by
  have halt := sufficient I depth (pairedTicks I) Tally.visit Tally.start le_rfl
  have same : (guidedPair I depth).1 = solo I depth := by
    rw [solo,run_eq]
    exact projection depth (pairedTicks I) (origin I) (aligned_start I) halt
  exact Prod.ext same ((guided_pair I depth).2.1.trans (congrArg some same))

theorem solo_halt (I : Input) (depth : ℕ) :
    let s := solo I depth
    s.pc = none ∧ memory s.stacks 0 = slots [] [] [] (encodeCount (count I)) ∧
      s.acc.steps = pairedTicks I ∧
      s.acc.runs = (walkPaired I countRuns WordRuns.start).1.2 ∧
      (∀ z, s.acc.hits z = ((allCodes I).filter (· == z)).length) ∧
      ∃ xs, CompletePackets I xs s := by
  have pass := guided_pair I depth
  dsimp only at pass
  rw [solo_pair] at pass
  exact ⟨pass.1,pass.2.2⟩

theorem empty_solo (depth : ℕ) :
    let s := solo (Points.antichain 0) depth
    s.pc = none ∧ s.acc.steps = 54806021878359603266699481585837885 ∧
      memory s.stacks 0 = slots [] [] [] (encodeCount 1) := by
  have pass := empty_guided depth
  dsimp only at pass
  rw [solo_pair] at pass
  exact ⟨pass.2.1,pass.2.2.1,pass.2.2.2.1⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness
