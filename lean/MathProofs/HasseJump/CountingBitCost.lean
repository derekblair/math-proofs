import MathProofs.HasseJump.CountingBitRows
import MathProofs.HasseJump.CountingEncodeRun

/-! # Caller cost of the nonadaptive one-bit reduction

Preparation and recovery run without a counter assumption. Only the
bound on recovery time is restricted to genuine replies.
-/

namespace HasseJump.WeightedCNF.JumpReduction
open HasseTreedepth Param CountingEncode CountingPosition
open HasseJump.AnchorOrder (Batch fours countFour)

variable {M : CostModel} {P : Problem} (r : JumpReduction M P)

def bitRows (x : P.base.I) := (r.ask x).map expand

theorem bit_deletions (x : P.base.I) (z : Row) (hz : z ∈ r.bitRows x)
    (p : AnchorOrder.Four × ℕ) (hp : p ∈ z.2) :
    (problem fours countFour).param p ≤ 2*((r.bound (P.base.param x))^2+1) := by
  unfold bitRows at hz
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
  change p ∈ (List.range (width q)).map (fun i => (q.2,i)) at hp
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
  exact r.deletions x q hq

theorem bit_size : FPTBound P.base fun x => csize (r.bitRows x) :=
  CountingPosition.charge (B := P.base) (t := fun qs => csize (qs.map expand))
    r.ask (expand_time (M := M)).2 r.question_size

theorem bit_reply_size : FPTBound P.base fun x => csize ((r.bitRows x).map reply) := by
  obtain ⟨g,d,bound⟩ := r.question_size
  refine ⟨fun k => 4*g k,d,fun x => ?_⟩
  rw [Nat.mul_assoc]
  exact (replies_le _).trans (Nat.mul_le_mul_left _ (bound x))

theorem bit_correct (x : P.base.I) :
    r.readBits (x,(r.bitRows x).map reply) = P.value x := by
  change r.read (x,(((r.ask x).map expand).map reply).map Batch.unbox) = P.value x
  rw [replies_eq,r.correct]

private theorem caller :
    ∃ t u, M.Runs r.bitRows t ∧ M.Runs r.readBits u ∧
      FPTBound P.base fun x => t x + u (x,(r.bitRows x).map reply) +
        csize (r.ask x) + csize (r.bitRows x) + csize ((r.bitRows x).map reply) := by
  obtain ⟨t,u,ask,read,base⟩ := r.cost
  obtain ⟨a,first⟩ := M.fst (α := P.base.I) (β := Batch.Mail)
  obtain ⟨b,second⟩ := M.snd (α := P.base.I) (β := Batch.Mail)
  obtain ⟨v,prepare,pv⟩ := (expand_time (M := M)).1
  obtain ⟨w,decode,pw⟩ := Batch.unbox_time (M := M)
  have copy : FPTBound P.base (fun _ => a+b) := ⟨fun _ => a+b,0,fun _ => by simp⟩
  have write := CountingPosition.charge (B := P.base) r.ask pv r.question_size
  have pass := CountingPosition.charge (B := P.base) (fun x => (r.bitRows x).map reply)
    pw r.bit_reply_size
  have extra := sum_time (sum_time copy write) pass
  obtain ⟨g,e,lim⟩ := sum_time (sum_time (sum_time base extra) r.bit_size) r.bit_reply_size
  have emit := M.comp ask prepare
  have parse := M.comp (M.pair first (M.comp second decode)) read
  refine ⟨_,_,emit,parse,g,e,fun x => ?_⟩
  apply le_trans _ (lim x)
  apply le_of_eq
  change t x + v (r.ask x) + (a + (b + w ((r.bitRows x).map reply)) +
    u (x,((r.bitRows x).map reply).map Batch.unbox)) + csize (r.ask x) +
    csize (r.bitRows x) + csize ((r.bitRows x).map reply) = _
  unfold bitRows
  rw [replies_eq]
  ac_rfl

def PositionCost : Prop :=
  ∃ (read : P.base.I × Batch.Mail → List ℕ) (t : P.base.I → ℕ) (u : P.base.I × Batch.Mail → ℕ),
    (∀ x, read (x,(r.bitRows x).map reply) = word (P.value x)) ∧
    M.Runs r.bitRows t ∧ M.Runs read u ∧
    FPTBound P.base fun x => t x + u (x,(r.bitRows x).map reply) +
      csize (r.ask x) + csize (r.bitRows x) + csize ((r.bitRows x).map reply) +
      csize (word (P.value x))

theorem position_cost (h : HasWidth M P.base P.value) : r.PositionCost := by
  have result := word_size h
  obtain ⟨w,⟨v,compute,hv⟩,small,le⟩ := h
  obtain ⟨t,u,ask,read,cost⟩ := r.caller
  obtain ⟨a,first⟩ := M.fst (α := P.base.I) (β := Batch.Mail)
  obtain ⟨b,emit,hb⟩ := (write_time (M := M)).1
  have copy : FPTBound P.base (fun _ => a) := ⟨fun _ => a,0,fun _ => by simp⟩
  have extra := sum_time (sum_time copy hv) (writer_bound small le hb)
  obtain ⟨g,e,lim⟩ := sum_time (sum_time cost extra) result
  let finish := fun z : P.base.I × Batch.Mail => write (r.readBits z,w z.1)
  refine ⟨finish,t,_,?_,ask,M.comp (M.pair read (M.comp first compute)) emit,g,e,fun x => ?_⟩
  · intro x
    unfold finish
    rw [r.bit_correct]
    exact write_eq _ _ (le x)
  · apply le_trans _ (lim x)
    apply le_of_eq
    change t x + (u (x,(r.bitRows x).map reply) + (a + v x) +
      b (r.readBits (x,(r.bitRows x).map reply),w x)) + csize (r.ask x) +
      csize (r.bitRows x) + csize ((r.bitRows x).map reply) + csize (word (P.value x)) = _
    rw [r.bit_correct]
    ac_rfl

end HasseJump.WeightedCNF.JumpReduction
