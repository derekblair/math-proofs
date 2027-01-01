import HasseStrictSlice
import HassePairedGaps

/-! Seek between requested intervals, then generate and strictly
consume a bounded packet stream for each interval. A caller can keep
the packets, or project each row before proceeding to the next gap.
Only the specification expands the packet stream. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.GapPackets
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

abbrev Receipt := (ℕ × ℕ) × List Packet

def decode (r : Receipt) := (r.1,r.2.flatMap Packet.words)
def reference (I : Input) (r : ℕ × ℕ) := (r,((allCodes I).drop r.1).take (r.2-r.1))

variable {α : Type} {I : Input}

private def go (emit : Receipt → α) (skip depth stop : ℕ) :
    Issued.Ranges → Active → List α → Option (Active × List α)
  | [], p, rev => some (travel pairedCode pairedMatch skip (stop-p.acc.steps) p,rev.reverse)
  | (a,b) :: xs, p, rev =>
    let q := travel pairedCode pairedMatch skip (a-p.acc.steps) p
    let ps := strictSlice pairedCode pairedMatch depth (b-a) q
    (ps.foldl (acceptPacket pairedCode pairedMatch) (some q)).bind fun u =>
      go emit skip depth stop xs u (emit ((a,b),ps) :: rev)

def collect (I : Input) (emit : Receipt → α) (skip depth stop : ℕ) (xs : Issued.Ranges) :=
  go emit skip depth stop xs (origin I) []

private theorem go_spec (emit : Receipt → α) (skip depth stop : ℕ)
    (fits : stop ≤ pairedTicks I) (xs : Issued.Ranges) (p : Checkpoint I) (rev : List α)
    (le : p.state.acc.steps ≤ stop) (order : Issued.Spaced p.state.acc.steps stop xs) :
    ∃ (u : Active) (rows : List Receipt), Aligned I u ∧ u.acc.steps = stop ∧
      go emit skip depth stop xs p.state rev = some (u,rev.reverse ++ rows.map emit) ∧
      rows.map decode = xs.map (reference I) := by
  induction xs generalizing p rev with
  | nil =>
    let u := p.seek skip (stop-p.state.acc.steps)
    refine ⟨u.state,[],u.valid,?_,by rewrite [go,List.map_nil,List.append_nil]; rfl,rfl⟩
    unfold u
    rw [Checkpoint.seek_time,Nat.add_sub_of_le le,min_eq_left fits]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    rw [Issued.Spaced] at order
    obtain ⟨before,pos,bound,rest⟩ := order
    let q := p.seek skip (a-p.state.acc.steps)
    let ps := strictSlice pairedCode pairedMatch depth (b-a) q.state
    let r := q.seek depth (b-a)
    have first : q.state.acc.steps = a := by
      unfold q
      rw [Checkpoint.seek_time,Nat.add_sub_of_le before,min_eq_left (by omega)]
    have last : r.state.acc.steps = b := by
      unfold r
      rw [Checkpoint.seek_time,first,Nat.add_sub_of_le pos.le,min_eq_left (bound.trans fits)]
    have pass : ps.foldl (acceptPacket pairedCode pairedMatch) (some q.state) = some r.state :=
      strictSlice_travel pairedCode pairedMatch depth (b-a) q.state
    obtain ⟨_,_,_,_,words⟩ := q.valid.strictSlice pairedMatch depth (b-a)
    rw [unread,List.map_drop,first] at words
    let head : Receipt := ((a,b),ps)
    have eq : decode head = reference I (a,b) := congrArg (Prod.mk (a,b)) words
    obtain ⟨u,rows,valid,time,out,spec⟩ :=
      ih r (emit head :: rev) (last.le.trans bound) (rest.weaken (by omega))
    refine ⟨u,head :: rows,valid,time,?_,by rw [List.map_cons,List.map_cons,eq,spec]⟩
    rw [go]
    change (ps.foldl (acceptPacket pairedCode pairedMatch) (some q.state)).bind
      (fun v => go emit skip depth stop xs v (emit head :: rev)) = _
    rw [pass]
    change go emit skip depth stop xs r.state (emit head :: rev) = _
    rw [out,List.reverse_cons,List.append_assoc,List.singleton_append,List.map_cons]

/-- No packet-acceptance assumption. The strict reader supplies the
state used to start the next seek, including when the last gap ends at halt. -/
theorem collect_spec (I : Input) (emit : Receipt → α) (skip depth stop : ℕ)
    (xs : Issued.Ranges) (fits : stop ≤ pairedTicks I) (order : Issued.Spaced 0 stop xs) :
    ∃ (u : Active) (rows : List Receipt), Aligned I u ∧ u.acc.steps = stop ∧
      collect I emit skip depth stop xs = some (u,rows.map emit) ∧
      rows.map decode = xs.map (reference I) :=
  go_spec (I := I) emit skip depth stop fits xs ⟨origin I,aligned_start I⟩ [] (Nat.zero_le _) order

end HasseCounting.Stack.SampleSweep.Segment.Witness.GapPackets
