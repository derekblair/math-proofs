import MathProofs.HasseJump.PairProjectionMail

/-! # Charging compression and recovery on the actual binary transcript -/

namespace HasseJump.WeightedCNF.JumpReduction
open HasseTreedepth Param PairProjection
open AnchorOrder (Batch fours)
open CountingEncode (word)

variable {M : CostModel} {P : Problem} (r : JumpReduction M P)

def envelopes (x : P.base.I) := (r.ask x).map send

def Doubled : Prop := ∀ x, ∀ q ∈ r.ask x, 2 * stars.param (send q).2 = fours.param q.2

def StarCost : Prop :=
  ∃ (read : P.base.I × Batch.Mail → List ℕ) (t : P.base.I → ℕ) (u : P.base.I × Batch.Mail → ℕ),
    (∀ x, read (x,(r.envelopes x).map receive) = word (P.value x)) ∧
    M.Runs r.envelopes t ∧ M.Runs read u ∧
    FPTBound P.base fun x => t x + u (x,(r.envelopes x).map receive) +
      csize (r.envelopes x) + csize ((r.envelopes x).map receive) + csize (word (P.value x))

theorem star_cost (h : r.WordCost) : r.StarCost := by
  obtain ⟨read,t,u,correct,ask,decode,cost⟩ := h
  obtain ⟨⟨v,pack,time⟩,size⟩ := pts_send (M := M)
  have extra := CountingPosition.charge (B := P.base) r.ask (time.add size) r.question_size
  obtain ⟨a,d,lim⟩ := sum_time cost extra
  have run := M.comp ask pack
  refine ⟨read,_,u,?_,run,decode,a,d,fun x => ?_⟩
  · intro x
    rw [envelopes,mail]
    exact correct x
  · apply le_trans _ (lim x)
    change t x + v (r.ask x) + u (x,(r.envelopes x).map receive) +
      csize (r.envelopes x) + csize ((r.envelopes x).map receive) + csize (word (P.value x)) ≤
      t x + u (x,(r.ask x).map Batch.bits) + csize (r.ask x) + csize ((r.ask x).map Batch.bits) +
        csize (word (P.value x)) + (v (r.ask x) + csize ((r.ask x).map send))
    rw [envelopes,mail]
    omega

theorem star_parameters (h : r.Doubled) (x : P.base.I) :
    (r.envelopes x).length ≤ r.bound (P.base.param x) ∧
      ∀ e ∈ r.envelopes x, stars.param e.2 ≤ (r.bound (P.base.param x))^2+1 ∧
        stars.size e.2 = fours.size e.1.2 / 2 := by
  constructor
  · rw [envelopes,List.length_map]
    exact r.calls x
  · intro e m
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
    have le := (h x q hq).le.trans (r.deletions x q hq)
    exact ⟨Nat.le_of_mul_le_mul_left le (by decide),size_compress q.2⟩

end HasseJump.WeightedCNF.JumpReduction
