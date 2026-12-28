import HasseBoundedOffer
import HassePacketExact

/-! Emit strictly readable packets for any requested number of original
instructions. The stopping time is clipped only by the first halt.
Neither the reference path nor the expanded words enter the program. -/
namespace HasseCounting.Stack.Replay.Batch
variable {K L : Type} [DecidableEq K] {P : Program K L}
  {es : List (Edge K L)} {t : Store K} {s : State K L Tally}

private def gather (P : Program K L) (eq : MatchPC L) (depth : ℕ) :
    ℕ → State K L Tally → List Packet → List Packet
  | 0, _, acc => acc.reverse
  | _+1, ⟨none,_,_⟩, acc => acc.reverse
  | n+1, ⟨some l,v,a⟩, acc =>
    let r := boundedOffer P eq depth l v n
    gather P eq depth (n+1-r.step.result.2.2.ticks)
      (deposit a r.step.result) (r.packet :: acc)
termination_by n _ _ => n
decreasing_by exact (boundedOffer P eq depth l v n).step.decreases

def strictSlice (P : Program K L) (eq : MatchPC L) (depth budget : ℕ)
    (s : State K L Tally) := gather P eq depth budget s []

private theorem gather_ok (h : OnLog P es t s) (eq : MatchPC L) (depth budget : ℕ)
    (acc : List Packet) :
    ∃ xs u, gather P eq depth budget s acc = acc.reverse ++ xs ∧
      xs.foldl (acceptPacket P eq) (some s) = some u ∧
      u.acc.steps = min (s.acc.steps + budget) es.length := by
  induction budget using Nat.strong_induction_on generalizing s acc with
  | h budget ih =>
    cases budget with
    | zero =>
      refine ⟨[],s,?_,rfl,(min_eq_left h.le).symm⟩
      rw [gather,List.append_nil]
    | succ n =>
      obtain ⟨pc,v,a⟩ := s
      cases pc with
      | none =>
        have last : a.steps = es.length := h.halt_iff.mp rfl
        refine ⟨[],_,?_,rfl,show a.steps = min (a.steps + (n+1)) es.length by omega⟩
        rw [gather,List.append_nil]
      | some l =>
        let r := boundedOffer P eq depth l v n
        have next : OnLog P es t (deposit a r.step.result) :=
          h.deposit (r := r.step.result) r.step.path
        obtain ⟨xs,u,rest,pass,time⟩ :=
          ih _ r.step.decreases (s := deposit a r.step.result) next (r.packet :: acc)
        refine ⟨r.packet :: xs,u,?_,?_,?_⟩
        · rw [gather]
          change gather P eq depth (n+1-r.step.result.2.2.ticks)
            (deposit a r.step.result) (r.packet :: acc) = _
          rw [rest,List.reverse_cons,List.append_assoc,List.singleton_append]
        · rw [List.foldl_cons,r.accept,pass]
        · rw [time,deposit_time,Nat.add_assoc,Nat.add_sub_of_le r.step.fits]

/-- Every returned grouping passes the independent strict reader.
The expansion is the requested prefix of the unread log, also for
budget zero, an already halted input and a request past halt. -/
theorem OnLog.strictSlice (h : OnLog P es t s) (eq : MatchPC L) (depth budget : ℕ) :
    let xs := Batch.strictSlice P eq depth budget s
    ∃ u, xs.foldl (acceptPacket P eq) (some s) = some u ∧
      OnLog P es t u ∧ u.acc.steps = min (s.acc.steps + budget) es.length ∧
      xs.flatMap Packet.words = (unread P es s).take budget := by
  obtain ⟨xs,u,out,pass,time⟩ := gather_ok h eq depth budget []
  have same : Batch.strictSlice P eq depth budget s = xs := out
  obtain ⟨valid,split⟩ := h.retry_sound (strict_retry pass)
  dsimp only
  rw [same]
  refine ⟨u,pass,valid,time,?_⟩
  have suffix : (unread P es s).drop budget = unread P es u := by
    rw [unread,unread,← List.map_drop,List.drop_drop,time]
    rcases le_total (s.acc.steps+budget) es.length with le | le
    · rw [min_eq_left le]
    · rw [min_eq_right le,List.drop_eq_nil_of_le le,List.drop_eq_nil_of_le le_rfl]
  have whole := List.take_append_drop budget (unread P es s)
  rw [suffix] at whole
  exact List.append_cancel_right (split.symm.trans whole.symm)

end HasseCounting.Stack.Replay.Batch
