import HassePacketObserver
import HasseStreamWindows

/-! Visit the normalized union by indexed instructions. Execute each
gap directly on the paired code. Hand *one* accumulator across every
boundary, so observers may depend on all previous configurations. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.PacketObserver
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {I : Input} {get : Index} {A : Type}

def fill (I : Input) (a b stop : ℕ) (get : Index) (o : StepObserver A) :
    Issued.Ranges → ℕ → A → Option A
  | [], j, z => visit get o (stop-j) j z
  | (lo,hi) :: gs, j, z =>
    match visit get o (lo-j) j z with
    | none => none
    | some w =>
      let r := (Tandem.reach I a b lo).block a (hi-lo) o w
      if r.1.time = hi then fill I a b stop get o gs hi r.2 else none

private theorem block_drop (p : Tandem I) (a lo hi stop : ℕ) (o : StepObserver A) (w : A)
    (start : p.time = lo) (le : lo ≤ hi) (right : hi ≤ stop) :
    (((pairedLog I).take stop).drop hi).foldl o.edge (p.block a (hi-lo) o w).2 =
      (((pairedLog I).take stop).drop lo).foldl o.edge w := by
  let es := (pairedLog I).take stop
  have slice : (es.drop lo).take (hi-lo) = ((pairedLog I).drop lo).take (hi-lo) := by
    unfold es
    rw [List.take_drop,List.take_drop,Nat.add_sub_of_le le,List.take_take,min_eq_left right]
  have both := List.take_append_drop (hi-lo) (es.drop lo)
  rw [List.drop_drop,Nat.add_sub_of_le le] at both
  rw [(p.block_spec a (hi-lo) o w).2,start,← slice,← List.foldl_append,both]

variable {stop : ℕ}

theorem fill_eq (h : Reads ((pairedLog I).take stop) get) (bound : stop ≤ pairedTicks I)
    (a b : ℕ) (o : StepObserver A) (gs : Issued.Ranges) (j : ℕ) (z : A)
    (live : j ≤ stop) (gaps : Issued.Spaced j stop gs) :
    fill I a b stop get o gs j z =
      some ((((pairedLog I).take stop).drop j).foldl o.edge z) := by
  have len : ((pairedLog I).take stop).length = stop :=
    List.length_take_of_le (bound.trans_eq (paired_log I).2.symm)
  induction gs generalizing j z with
  | nil =>
    obtain ⟨w,pass,rest⟩ := visit_cut h o j stop z live len.ge
    rw [List.drop_eq_nil_of_le len.le,List.foldl_nil] at rest
    rw [fill,pass,rest]
  | cons g gs ih =>
    obtain ⟨lo,hi⟩ := g
    rw [Issued.Spaced] at gaps
    obtain ⟨left,pos,right,tail⟩ := gaps
    obtain ⟨w,pass,rest⟩ := visit_cut h o j lo z left ((pos.le.trans right).trans_eq len.symm)
    let p := Tandem.reach I a b lo
    have start : p.time = lo := (Tandem.reach_time I a b lo).trans
      (min_eq_left (pos.le.trans (right.trans bound)))
    have endTime : (p.block a (hi-lo) o w).1.time = hi := by
      rw [(p.block_spec a (hi-lo) o w).1,start,Nat.add_sub_of_le pos.le,
        min_eq_left (right.trans bound)]
    rw [fill,pass]
    change (if (p.block a (hi-lo) o w).1.time = hi then
      fill I a b stop get o gs hi (p.block a (hi-lo) o w).2 else none) = _
    rw [ite_eq_left endTime,ih hi _ right (tail.weaken (Nat.le_succ hi)),
      block_drop p a lo hi stop o w start pos.le right,rest]

/-- Reject a malformed schedule before consulting the index. A
successful count credits just the union, although the observer also
processes every intervening edge and the final suffix. -/
def observe (I : Input) (a b stop : ℕ) (get : Index) (o : StepObserver A) (xs : Issued.Ranges)
    (z : A) : Option (ℕ × A) :=
  match Issued.count stop xs with
  | none => none
  | some n => (fill I a b stop get o (Issued.gaps stop xs) 0 z).map (fun w => (n,w))

theorem observe_eq (h : Reads ((pairedLog I).take stop) get) (bound : stop ≤ pairedTicks I)
    (a b : ℕ) (o : StepObserver A) (xs : Issued.Ranges) (z : A) :
    observe I a b stop get o xs z =
      (Issued.count stop xs).map (fun n => (n,((pairedLog I).take stop).foldl o.edge z)) := by
  rw [observe]
  cases count : Issued.count stop xs with
  | none => rfl
  | some n =>
    have eq := fill_eq h bound a b o _ 0 z (Nat.zero_le _) (Issued.gaps_exact count).1
    rw [List.drop_zero] at eq
    simp only [eq,Option.map_some]

theorem observe_complete (h : Reads (pairedLog I) get) (a b : ℕ) (o : StepObserver A)
    (xs : Issued.Ranges) (z : A) :
    observe I a b (pairedTicks I) get o xs z =
      (Issued.count (pairedTicks I) xs).map (fun n => (n,(pairedLog I).foldl o.edge z)) := by
  have all := List.take_of_length_le (paired_log I).2.le
  have read : Reads ((pairedLog I).take (pairedTicks I)) get := by rw [all]; exact h
  have eq := observe_eq read le_rfl a b o xs z
  rwa [all] at eq

end HasseCounting.Stack.SampleSweep.Segment.Witness.PacketObserver
