import HassePacketLookup
import HassePairedGuided
import HasseTandem

/-! An ordered fold on a strict index. One call to the observer per
position, even inside a repeated band. The statement retains the unread
suffix, so a different executor can take over at the next position. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.PacketObserver
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

abbrev Index := ℕ → Option PairedShot

def Reads (es : List PairedEdge) (get : Index) : Prop :=
  ∀ j < es.length, ∃ l v, get j = some (expose pairedCode l v) ∧
    es[j]? = some (expose pairedCode l v).edge

variable {I : Input} {es : List PairedEdge} {get : Index} {A : Type}

theorem reads_prefix {xs : List Packet} {u : Active}
    (ok : xs.foldl (acceptPacket pairedCode pairedMatch) (some (origin I)) = some u) :
    Reads ((pairedLog I).take u.acc.steps) (lookupPackets pairedCode pairedMatch (origin I) xs) := by
  intro j lt
  obtain ⟨vs,reader,size,split,_⟩ := packet_slice (aligned_start I) ok
  have length := congrArg List.length split
  simp only [show (origin I).acc.steps = 0 from rfl,List.length_drop,List.length_append,size]
    at length
  rw [List.length_take] at lt
  have live : j < u.acc.steps := by omega
  obtain ⟨x,hit,step,_⟩ := packet_lookup (aligned_start I) ok j (by omega)
  rw [show (origin I).acc.steps = 0 from rfl,Nat.zero_add] at step
  rw [reader] at hit ⊢
  obtain ⟨l,v,rfl⟩ := findShot_exposed pairedCode hit
  exact ⟨l,v,hit,(List.getElem?_take_of_lt live).trans step.1⟩

theorem reads_packets {xs : List Packet} {u : Active} (ok : CompletePackets I xs u) :
    Reads (pairedLog I) (lookupPackets pairedCode pairedMatch (origin I) xs) := by
  have h := reads_prefix ok.1
  have valid := ((aligned_start I).retry_sound (strict_retry ok.1)).1
  rwa [valid.halt_iff.mp ok.2,List.take_length] at h

def visit (get : Index) (o : StepObserver A) : ℕ → ℕ → A → Option A
  | 0, _, z => some z
  | n+1, j, z =>
    match get j with
    | none => none
    | some x => visit get o n (j+1) (o.visit z x)

theorem visit_rest (h : Reads es get) (o : StepObserver A) (n j : ℕ) (z : A)
    (room : j+n ≤ es.length) :
    ∃ w, visit get o n j z = some w ∧
      (es.drop (j+n)).foldl o.edge w = (es.drop j).foldl o.edge z := by
  induction n generalizing j z with
  | zero => exact ⟨z,rfl,rfl⟩
  | succ n ih =>
    have live : j < es.length := by omega
    obtain ⟨l,v,hit,edge⟩ := h j live
    rw [List.getElem?_eq_getElem live] at edge
    obtain ⟨w,pass,rest⟩ := ih (j+1) (o.visit z (expose pairedCode l v)) (by omega)
    refine ⟨w,?_,?_⟩
    · rw [visit,hit]
      exact pass
    · rw [show j+n.succ = j+1+n by omega,rest,List.drop_eq_getElem_cons live,
        List.foldl_cons,Option.some.inj edge,o.agree]

theorem visit_cut (h : Reads es get) (o : StepObserver A) (lo hi : ℕ) (z : A)
    (left : lo ≤ hi) (right : hi ≤ es.length) :
    ∃ w, visit get o (hi-lo) lo z = some w ∧
      (es.drop hi).foldl o.edge w = (es.drop lo).foldl o.edge z := by
  have ok := visit_rest h o (hi-lo) lo z
    (by rw [Nat.add_sub_of_le left]; exact right)
  rwa [Nat.add_sub_of_le left] at ok

end HasseCounting.Stack.SampleSweep.Segment.Witness.PacketObserver
