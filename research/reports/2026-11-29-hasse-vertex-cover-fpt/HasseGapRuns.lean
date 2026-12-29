import HasseCheckpointRuns

/-! Measure changes within each gap using two grouped cuts per gap.
Advance to just after its first word, then to the end. This excludes
the incoming change even if the previous word was different. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.GapRuns
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

abbrev Table := List ((ℕ × ℕ) × WordRuns)

def tabulate (bs : Reissue.Blocks) : Table :=
  bs.map fun r => ((r.1,r.1+r.2.length),r.2.foldl WordRuns.one WordRuns.start)

variable {I : Input}

private def go (depth stop : ℕ) :
    Issued.Ranges → Checkpoint I → Table → Checkpoint I × Table
  | [], p, rev => (p.seek depth (stop-p.state.acc.steps),rev.reverse)
  | (a,b) :: xs, p, rev =>
    let q := p.seek depth (a+1-p.state.acc.steps)
    let r := q.seek depth (b-(a+1))
    go depth stop xs r (((q.state.acc.steps-1,r.state.acc.steps),q.runSlice r) :: rev)

def survey (I : Input) (depth stop : ℕ) (xs : Issued.Ranges) :=
  go (I := I) depth stop xs ⟨origin I,aligned_start I⟩ []

private theorem go_spec (depth stop : ℕ) (fits : stop ≤ pairedTicks I)
    (xs : Issued.Ranges) (p : Checkpoint I) (rev : Table) (le : p.state.acc.steps ≤ stop)
    (order : Issued.Spaced p.state.acc.steps stop xs) :
    (go depth stop xs p rev).1.state.acc.steps = stop ∧
    (go depth stop xs p rev).2 = rev.reverse ++ tabulate (Reissue.slices I xs) := by
  induction xs generalizing p rev with
  | nil =>
    refine ⟨?_,(List.append_nil _).symm⟩
    change (p.seek depth (stop-p.state.acc.steps)).state.acc.steps = _
    rw [Checkpoint.seek_time,Nat.add_sub_of_le le,min_eq_left fits]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    rw [Issued.Spaced] at order
    obtain ⟨before,pos,bound,rest⟩ := order
    let q := p.seek depth (a+1-p.state.acc.steps)
    let r := q.seek depth (b-(a+1))
    let words := ((allCodes I).drop a).take (b-a)
    have first : q.state.acc.steps = a+1 := by
      unfold q
      have early : p.state.acc.steps ≤ a+1 := by omega
      rw [Checkpoint.seek_time,Nat.add_sub_of_le early,min_eq_left (by omega)]
    have last : r.state.acc.steps = b := by
      unfold r
      rw [Checkpoint.seek_time,first,Nat.add_sub_of_le pos,min_eq_left (bound.trans fits)]
    have size : a+words.length = b := by
      simp only [words,List.length_take,List.length_drop,(capture_all I).2]
      omega
    let row := ((q.state.acc.steps-1,r.state.acc.steps),q.runSlice r)
    obtain ⟨time,out⟩ := ih r (row :: rev) (last.le.trans bound) (rest.weaken (by omega))
    refine ⟨time,?_⟩
    change (go depth stop xs r (row :: rev)).2 = rev.reverse ++
      (((a,a+words.length),words.foldl WordRuns.one WordRuns.start) :: tabulate (Reissue.slices I xs))
    rw [out,List.reverse_cons,List.append_assoc,List.singleton_append,size]
    unfold row
    rw [first,last,Nat.add_sub_cancel,q.runSlice_eq r first last pos]

theorem survey_spec (I : Input) (depth other stop : ℕ) (xs : Issued.Ranges)
    (fits : stop ≤ pairedTicks I) (order : Issued.Spaced 0 stop xs) :
    (survey I depth stop xs).1.state.acc.steps = stop ∧
    (survey I depth stop xs).2 = tabulate (Reissue.replay I other stop xs).2 := by
  rw [(Reissue.replay_spec I other stop xs fits order).2]
  exact go_spec (I := I) depth stop fits xs ⟨origin I,aligned_start I⟩ [] (Nat.zero_le _) order

/-- Two separately started sweeps give summaries of the same individual
blocks, with the same final control and stacks, even at first halt. -/
theorem compare (p : Checkpoint I) (keys : List ℕ) (a b d : ℕ) {xs : Issued.Ranges} {n : ℕ}
    (valid : Issued.count p.state.acc.steps xs = some n) :
    let stop := p.state.acc.steps
    let holes := Issued.gaps stop xs
    let f := GapFrequency.survey I keys a stop holes
    let r := survey I b stop holes
    let blocks := (Reissue.replay I d stop holes).2
    cfg f.1.state.pc (memory f.1.state.stacks 0) = cfg r.1.state.pc (memory r.1.state.stacks 0) ∧
      f.2 = GapFrequency.tabulate keys blocks ∧ r.2 = tabulate blocks := by
  have fits := p.valid.le.trans_eq (paired_log I).2
  have order := (Issued.gaps_exact valid).1
  obtain ⟨ft,fs⟩ := GapFrequency.survey_spec I keys a d _ _ fits order
  obtain ⟨rt,rs⟩ := survey_spec I b d _ _ fits order
  let holes := Issued.gaps p.state.acc.steps xs
  exact ⟨Recorder.same_config (GapFrequency.survey I keys a p.state.acc.steps holes).1.valid
    (survey I b p.state.acc.steps holes).1.valid (ft.trans rt.symm),fs,rs⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness.GapRuns
