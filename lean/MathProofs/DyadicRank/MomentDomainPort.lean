import MathProofs.DyadicRank.MomentDomainCharge

/-! The local formulas read a seed and return all signed entries on the short port. -/
noncomputable section
namespace DyadicRank.MomentDomain
open Batch (bits)
open MomentWire (Cells probe probe_eq port seed seedBits flush flush_eq)
open MomentReuse (Answer Keeps flush_stored)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p : ℕ}

def deliver (P : MomentTwin.Plan n) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) : MomentChoice.Reply n M p :=
  let a := probe (port n M p) s
  if a.1 then
    let z := seed n M p s
    let x := write P N M w z.1
    let y := flush ((2+p)*n) x.1 s
    let cost := x.2 + (z.2+y.cost)
    (some {y with cost := cost},a.2+cost)
  else (none,a.2)

theorem deliver_iff (P : MomentTwin.Plan n) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) :
    (deliver P N M w s).1 ≠ none ↔ port n M p ≤ s.length := by
  by_cases h : port n M p ≤ s.length <;> simp [deliver,(probe_eq (port n M p) s).1,h]

set_option maxHeartbeats 1000000 in
theorem deliver_spec (P : MomentTwin.Plan n) (o : Order (Fin n)) (N : Input n)
    (hs : P.Sound N) (hp : 0 < p) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (s : Cells) :
    let y := deliver P N M w s
    (port n M p ≤ s.length → Answer N M w s 0 y.1) ∧
      y.2 ≤ MomentTwin.fixed n (bits n) (bits M) p +
        (MomentTicket.volume P N*MomentTwin.rate (bits n) (bits M) p + (12*port n M p+1)) := by
  obtain ⟨ht,hc⟩ := probe_eq (port n M p) s
  by_cases h : port n M p ≤ s.length
  · obtain ⟨hi,ho⟩ := max_le_iff.mp h
    have hz : (seed n M p s).2 = 3*seedBits n M p := MomentWire.sample_cost hi
    obtain ⟨he,hy,hu⟩ := write_spec hs hp o hn M w hm hw (seed n M p s).1
    have hf := hu.trans (charge_bound P N M p)
    obtain ⟨hd,_,_,hv⟩ := flush_eq hy ho
    simp only [deliver,ht,decide_eq_true h,if_pos rfl,hc,min_eq_left h]
    constructor
    · intro _
      refine ⟨_,rfl,?_,?_,flush_stored hy (Keeps.refl 0 s) ho⟩
      · exact (congrArg (Cache.readInts (Role p) (Fin n)) hd).trans he
      · exact (congrArg Array.size hd).trans hy
    · rw [hv,hz]
      unfold port MomentWire.answerBits
      omega
  · simp only [deliver,ht,decide_eq_true_eq,if_neg h,hc]
    exact ⟨fun hh => (h hh).elim,by omega⟩

end DyadicRank.MomentDomain
