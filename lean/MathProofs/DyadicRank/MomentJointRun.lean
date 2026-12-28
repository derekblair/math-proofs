import MathProofs.DyadicRank.MomentJointPrice

/-! The two sides overlap at the chosen vertex. They are offered
together even if one is idle. The cost comparison can reject them. -/
noncomputable section
namespace DyadicRank.MomentJoint
open Batch (bits)
open MomentWire (Cells answerBits probe probe_eq)
open MomentDuo (Spec)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M z : ℕ}

def run (o : Order (Fin n)) (N : Input n) (u : Fin n) (M : ℕ) (w : Rows n p) (s : Cells) :
    MomentChoice.Reply n M p :=
  let a := probe (answerBits n M p) s
  if a.1 then
    let b := select o N u M w s
    let y := route o N u M w b.1 b.2.1
    (y.1,a.2+MomentPacked.rest N M p+b.2.2+y.2)
  else (none,a.2)

theorem short (o : Order (Fin n)) (N : Input n) (u : Fin n) (M : ℕ) (w : Rows n p)
    (s : Cells) (h : s.length < answerBits n M p) :
    run o N u M w s = (none,3*s.length+1) := by
  obtain ⟨ht,hc⟩ := probe_eq (answerBits n M p) s
  simp only [run,ht,decide_eq_true_eq,ite_eq_right (not_le.mpr h),hc,min_eq_right h.le]

set_option maxHeartbeats 1500000 in
theorem exact_run (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (u : Fin n) (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (hp : 3 ≤ p) (s : Cells) :
    Spec N M w s (request o N u M w) (boundary o N u M w)
      (fixed N u M p+budget o N u M w) (run o N u M w s) := by
  have hpos : 2 ≤ p := by omega
  by_cases h : answerBits n M p ≤ s.length
  · obtain ⟨he,hk,hv⟩ := select_spec o N u w hm hw hp s h
    obtain ⟨ha,hb,hc⟩ := route_spec o N hn u w hm hw hpos (select o N u M w s).2.1
    obtain ⟨ht,hd⟩ := probe_eq (answerBits n M p) s
    simp only [run,ht,decide_eq_true h,ite_eq_left rfl,hd,min_eq_left h,he]
    refine ⟨ha.trans (by rw [hk.size]),fun hr => MomentRediscover.carry hk le_rfl
      (hb (hr.trans_eq hk.size.symm)),?_⟩
    rw [Nat.add_assoc _ (route _ _ _ _ _ _ _).2]
    exact Nat.add_le_add (Nat.add_le_add_left hv _) hc
  · have hf : ¬ request o N u M w ≤ s.length :=
      fun he => h ((le_max_right _ _).trans ((span_le o N u M w).trans he))
    have hc : request o N u M w ≤ budget o N u M w :=
      (Nat.le_add_left _ _).trans (route_spec o N hn u w hm hw hpos s).2.2
    rw [short o N u M w s (lt_of_not_ge h)]
    exact ⟨iff_of_false (fun g => g rfl) hf,fun hr => (hf hr).elim,
      Nat.add_le_add (by unfold fixed; omega) hc⟩

theorem priced {o : Order (Fin n)} {N : Input n} {u : Fin n} {w : Rows n p}
    (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 3 ≤ p)
    (hz : coefficient o N u M w ≤ z) (s : Cells) :
    Spec N M w s (request o N u M w) (boundary o N u M w)
      (z*rate (bits n) (bits M) p) (run o N u M w s) := by
  obtain ⟨ha,hb,hc⟩ := exact_run o N hn u M w hm hw hp s
  exact ⟨ha,hb,hc.trans (total_le o N u M w hz)⟩

end DyadicRank.MomentJoint
