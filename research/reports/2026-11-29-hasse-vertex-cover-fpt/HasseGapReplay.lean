import HasseMissingRanges
import HassePairedCuts

/-! Replay a sequence of disjoint windows from the header. A single
cursor travels between windows. Within a window every instruction
passes through Checkpoint.observe, including a possible final halt. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.Reissue
open HasseVertexCoverFPT Replay.Batch
open Replay.Batch.Issued
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

abbrev Blocks := List (ℕ × List ℕ)

def spans (bs : Blocks) : Ranges :=
  bs.map fun r => (r.1,r.1+r.2.length)

def Reads (bs : Blocks) (i z : ℕ) : Prop :=
  ∃ r ∈ bs, r.1 ≤ i ∧ r.2[i-r.1]? = some z

variable {I : Input}

private def go (depth stop : ℕ) :
    Ranges → Checkpoint I → Blocks → Checkpoint I × Blocks
  | [], p, rev => (p.seek depth (stop-p.state.acc.steps),rev.reverse)
  | (a,b) :: xs, p, rev =>
    let q := p.seek depth (a-p.state.acc.steps)
    let r := q.observe (b-a)
    go depth stop xs r.1 ((q.state.acc.steps,r.2) :: rev)

def replay (I : Input) (depth stop : ℕ) (xs : Ranges) :=
  go (I := I) depth stop xs ⟨origin I,aligned_start I⟩ []

/-- Only the specification constructs slices of the uncompressed log. -/
def slices (I : Input) (xs : Ranges) : Blocks :=
  xs.map fun r => (r.1,((allCodes I).drop r.1).take (r.2-r.1))

private theorem go_spec (depth stop : ℕ) (fits : stop ≤ pairedTicks I)
    (xs : Ranges) (p : Checkpoint I) (rev : Blocks) (le : p.state.acc.steps ≤ stop)
    (order : Spaced p.state.acc.steps stop xs) :
    (go depth stop xs p rev).1.state.acc.steps = stop ∧
      (go depth stop xs p rev).2 = rev.reverse ++ slices I xs := by
  induction xs generalizing p rev with
  | nil =>
    refine ⟨?_,(List.append_nil _).symm⟩
    change (p.seek depth (stop-p.state.acc.steps)).state.acc.steps = _
    rw [Checkpoint.seek_time,Nat.add_sub_of_le le,min_eq_left fits]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    rw [Spaced] at order
    obtain ⟨before,pos,bound,rest⟩ := order
    let q := p.seek depth (a-p.state.acc.steps)
    let r := q.observe (b-a)
    have first : q.state.acc.steps = a := by
      unfold q
      rw [Checkpoint.seek_time,Nat.add_sub_of_le before,min_eq_left (by omega)]
    have last : r.1.state.acc.steps = b := by
      change (q.observe (b-a)).1.state.acc.steps = _
      rw [(q.observe_spec (b-a)).1,first,Nat.add_sub_of_le pos.le,min_eq_left (bound.trans fits)]
    have words : r.2 = ((allCodes I).drop a).take (b-a) := by
      change (q.observe (b-a)).2 = _
      rw [(q.observe_spec (b-a)).2,first]
    obtain ⟨time,out⟩ := ih r.1 ((q.state.acc.steps,r.2) :: rev) (last.le.trans bound)
      (rest.weaken (by omega))
    refine ⟨time,?_⟩
    change (go depth stop xs r.1 ((q.state.acc.steps,r.2) :: rev)).2 = _
    rewrite [out,List.reverse_cons,List.append_assoc,List.singleton_append,first,words]; rfl

theorem replay_spec (I : Input) (depth stop : ℕ) (xs : Ranges)
    (fits : stop ≤ pairedTicks I) (order : Spaced 0 stop xs) :
    (replay I depth stop xs).1.state.acc.steps = stop ∧
      (replay I depth stop xs).2 = slices I xs :=
  go_spec (I := I) depth stop fits xs ⟨origin I,aligned_start I⟩ [] (Nat.zero_le _) order

theorem spans_slices (I : Input) {lo stop : ℕ} {xs : Ranges}
    (fits : stop ≤ pairedTicks I) (order : Spaced lo stop xs) :
    spans (slices I xs) = xs := by
  induction xs generalizing lo with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    rw [Spaced] at order
    change (a,a+(((allCodes I).drop a).take (b-a)).length) :: spans (slices I xs) =
      (a,b) :: xs
    rw [ih (lo := b+1) order.2.2.2,List.length_take,List.length_drop,(capture_all I).2,
      min_eq_left (by omega),Nat.add_sub_of_le order.2.1.le]

theorem reads_slices (I : Input) (xs : Ranges) (i z : ℕ) :
    Reads (slices I xs) i z ↔ Contains xs i ∧ (allCodes I)[i]? = some z := by
  constructor
  · rintro ⟨r,h,le,hit⟩
    obtain ⟨⟨a,b⟩,mem,rfl⟩ := List.mem_map.mp h
    change a ≤ i at le
    change (((allCodes I).drop a).take (b-a))[i-a]? = some z at hit
    have len := (List.getElem?_eq_some_iff.mp hit).1
    rw [List.length_take] at len
    have lt : i-a < b-a := by omega
    rw [List.getElem?_take_of_lt lt,List.getElem?_drop,Nat.add_sub_of_le le] at hit
    exact ⟨⟨(a,b),mem,le,show i < b by omega⟩,hit⟩
  · rintro ⟨⟨⟨a,b⟩,mem,le,lt⟩,hit⟩
    change a ≤ i at le
    change i < b at lt
    refine ⟨(a,((allCodes I).drop a).take (b-a)),List.mem_map.mpr ⟨(a,b),mem,rfl⟩,le,?_⟩
    change (((allCodes I).drop a).take (b-a))[i-a]? = some z
    rw [List.getElem?_take_of_lt (by omega : i-a < b-a),List.getElem?_drop,
      Nat.add_sub_of_le le,hit]

end HasseCounting.Stack.SampleSweep.Segment.Witness.Reissue
