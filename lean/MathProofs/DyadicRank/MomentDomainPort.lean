import MathProofs.DyadicRank.MomentDomainIndex

/-! Sample the seed before reusing the first three fields for records.
Read the formulas from the collected index. The answer covers the slot. -/
noncomputable section
namespace DyadicRank.MomentDomain
open Batch (bits)
open MomentWire (Cells probe probe_eq port seed seedBits flush flush_eq)
open MomentReuse (Answer Stored flush_stored)
open MomentTicket (build slot issues)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p : ℕ}

def deliver (P : MomentTwin.Plan n) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) : MomentChoice.Reply n M p :=
  let a := probe (port n M p) s
  if a.1 then
    let z := seed n M p s
    let a' := build P N s
    let x := output P a'.1 M w z.1
    let y := flush ((2+p)*n) x.1 a'.2.1
    let cost := x.2 + (z.2+y.cost) + a'.2.2
    (some {y with cost := cost},a.2+cost)
  else (none,a.2)

theorem deliver_iff (P : MomentTwin.Plan n) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) :
    (deliver P N M w s).1 ≠ none ↔ port n M p ≤ s.length := by
  by_cases h : port n M p ≤ s.length <;> simp [deliver,(probe_eq (port n M p) s).1,h]

set_option maxHeartbeats 1500000 in
theorem deliver_spec (P : MomentTwin.Plan n) (o : Order (Fin n)) (N : Input n)
    (hs : P.Sound N) (hp : 0 < p) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (s : Cells) :
    let y := deliver P N M w s
    (port n M p ≤ s.length → Answer N M w s 0 y.1) ∧
      y.2 ≤ MomentTwin.fixed n (bits n) (bits M) p +
        (MomentTicket.volume P N*MomentTwin.rate (bits n) (bits M) p +
          (12*port n M p+1) + issues P N*(6*slot n)) := by
  obtain ⟨ht,hc⟩ := probe_eq (port n M p) s
  by_cases h : port n M p ≤ s.length
  · obtain ⟨hi,ho⟩ := max_le_iff.mp h
    have hz : (seed n M p s).2 = 3*seedBits n M p := MomentWire.sample_cost hi
    obtain ⟨he,hy,hu⟩ := write_spec hs hp o hn M w hm hw (seed n M p s).1
    have hf := hu.trans (charge_bound P N M p)
    have hslot := MomentTicket.fits n M hp
    obtain ⟨hj,hk,hb⟩ := MomentTicket.build_spec P N (hslot.trans ho)
    obtain ⟨hd,_,_,hv⟩ := flush_eq hy (ho.trans_eq hk.size.symm)
    have ha := flush_stored hy hk ho
    change Stored s (slot n) (MomentWire.answerBits n M p) _ at ha
    unfold Stored at ha
    rw [max_eq_right hslot] at ha
    simp only [deliver,ht,decide_eq_true h,ite_eq_left rfl,hc,min_eq_left h,hj,output_eq,hb]
    constructor
    · intro _
      refine ⟨_,rfl,?_,?_,?_⟩
      · exact (congrArg (Cache.readInts (Role p) (Fin n)) hd).trans he
      · exact (congrArg Array.size hd).trans hy
      · unfold Stored
        rw [max_eq_right (Nat.zero_le _)]
        exact ha
    · rw [hv,hz]
      unfold port MomentWire.answerBits
      omega
  · simp only [deliver,ht,decide_eq_true_eq,ite_eq_right h,hc]
    exact ⟨fun hh => (h hh).elim,by omega⟩

end DyadicRank.MomentDomain
