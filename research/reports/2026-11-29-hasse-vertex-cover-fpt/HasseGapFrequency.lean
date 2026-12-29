import HasseCheckpointFrequency
import HassePairedGaps

/-! Measure a list of disjoint intervals with one cursor. Keep positive
counts for the requested words together with both absolute clocks.
The specification uses individual reissue at an independent depth. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.GapFrequency
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

abbrev Table := List ((ℕ × ℕ) × List (ℕ × ℕ))

def bins (keys : List ℕ) (f : ℕ → ℕ) :=
  (keys.map fun z => (z,f z)).filter fun r => decide (0 < r.2)

def tabulate (keys : List ℕ) (bs : Reissue.Blocks) : Table :=
  bs.map fun r => ((r.1,r.1+r.2.length),bins keys fun z => (r.2.filter (· == z)).length)

variable {I : Input}

private def go (keys : List ℕ) (depth stop : ℕ) :
    Issued.Ranges → Checkpoint I → Table → Checkpoint I × Table
  | [], p, rev => (p.seek depth (stop-p.state.acc.steps),rev.reverse)
  | (a,b) :: xs, p, rev =>
    let q := p.seek depth (a-p.state.acc.steps)
    let r := q.seek depth (b-a)
    go keys depth stop xs r
      (((q.state.acc.steps,r.state.acc.steps),bins keys (q.frequency r)) :: rev)

def survey (I : Input) (keys : List ℕ) (depth stop : ℕ) (xs : Issued.Ranges) :=
  go (I := I) keys depth stop xs ⟨origin I,aligned_start I⟩ []

private theorem go_spec (keys : List ℕ) (depth stop : ℕ) (fits : stop ≤ pairedTicks I)
    (xs : Issued.Ranges) (p : Checkpoint I) (rev : Table) (le : p.state.acc.steps ≤ stop)
    (order : Issued.Spaced p.state.acc.steps stop xs) :
    (go keys depth stop xs p rev).1.state.acc.steps = stop ∧
    (go keys depth stop xs p rev).2 = rev.reverse ++ tabulate keys (Reissue.slices I xs) := by
  induction xs generalizing p rev with
  | nil =>
    refine ⟨?_,(List.append_nil _).symm⟩
    change (p.seek depth (stop-p.state.acc.steps)).state.acc.steps = _
    rw [Checkpoint.seek_time,Nat.add_sub_of_le le,min_eq_left fits]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    rw [Issued.Spaced] at order
    obtain ⟨before,pos,bound,rest⟩ := order
    let q := p.seek depth (a-p.state.acc.steps)
    let r := q.seek depth (b-a)
    let words := ((allCodes I).drop a).take (b-a)
    have first : q.state.acc.steps = a := by
      unfold q
      rw [Checkpoint.seek_time,Nat.add_sub_of_le before,min_eq_left (by omega)]
    have last : r.state.acc.steps = b := by
      unfold r
      rw [Checkpoint.seek_time,first,Nat.add_sub_of_le pos.le,min_eq_left (bound.trans fits)]
    have size : a+words.length = b := by
      rw [show words = ((allCodes I).drop a).take (b-a) from rfl,List.length_take,
        List.length_drop,(capture_all I).2,min_eq_left (by omega),Nat.add_sub_of_le pos.le]
    have eq : q.frequency r = fun z => (words.filter (· == z)).length :=
      funext fun z => q.frequency_eq r z first last pos.le
    let row := ((q.state.acc.steps,r.state.acc.steps),bins keys (q.frequency r))
    obtain ⟨time,out⟩ := ih r (row :: rev) (last.le.trans bound) (rest.weaken (by omega))
    refine ⟨time,?_⟩
    change (go keys depth stop xs r (row :: rev)).2 = rev.reverse ++
      (((a,a+words.length),bins keys (fun z => (words.filter (· == z)).length)) ::
        tabulate keys (Reissue.slices I xs))
    rw [out,List.reverse_cons,List.append_assoc,List.singleton_append,size]
    unfold row
    rw [first,last,eq]

theorem survey_spec (I : Input) (keys : List ℕ) (depth other stop : ℕ) (xs : Issued.Ranges)
    (fits : stop ≤ pairedTicks I) (order : Issued.Spaced 0 stop xs) :
    (survey I keys depth stop xs).1.state.acc.steps = stop ∧
    (survey I keys depth stop xs).2 = tabulate keys (Reissue.replay I other stop xs).2 := by
  rw [(Reissue.replay_spec I other stop xs fits order).2]
  exact go_spec (I := I) keys depth stop fits xs ⟨origin I,aligned_start I⟩ [] (Nat.zero_le _) order

/-- The replay finishes in the original configuration even when the
last gap reaches halt. Overlaps in the input schedule are permitted. -/
theorem complement (p : Checkpoint I) (keys : List ℕ) (depth other : ℕ)
    {xs : Issued.Ranges} {n : ℕ} (valid : Issued.count p.state.acc.steps xs = some n) :
    let stop := p.state.acc.steps
    let holes := Issued.gaps stop xs
    let result := survey I keys depth stop holes
    cfg result.1.state.pc (memory result.1.state.stacks 0) = cfg p.state.pc (memory p.state.stacks 0) ∧
    result.2 = tabulate keys (Reissue.replay I other stop holes).2 := by
  have fits := p.valid.le.trans_eq (paired_log I).2
  obtain ⟨time,out⟩ := survey_spec I keys depth other _ _ fits (Issued.gaps_exact valid).1
  let holes := Issued.gaps p.state.acc.steps xs
  exact ⟨Recorder.same_config (survey I keys depth p.state.acc.steps holes).1.valid p.valid time,out⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness.GapFrequency
