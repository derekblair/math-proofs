import MathProofs.DyadicRank.MomentSepSearch
import MathProofs.DyadicRank.MomentJointAuto

/-! Probe just the answer before discovering and comparing.
The left and right calls can still decline at any depth.
Lookup, count and input preparation have logical allowances. -/
noncomputable section
namespace DyadicRank.MomentSep
open Batch (bits)
open MomentDuo (Spec)
open MomentTrial (base)
open MomentWire (Cells answerBits probe probe_eq)
open Route (Input)
open Sieve Sieve.Pinned
variable {n M p : ℕ} {N : Input n} {w : Rows n p}

def front (h i u p : ℕ) :=
  MomentJoint.searchRate h u p + 8*MomentDuo.lookupRate h p + 24*width h i

def setup (N : Input n) (M p : ℕ) :=
  base N * front (bits n) (bits (Arena.entries N)) (bits M) p + MomentPacked.rest N M p

def execute (o : Order (Fin n)) (N : Input n) (S : Finset (Fin n))
    (M : ℕ) (w : Rows n p) (s : Cells) : MomentChoice.Reply n M p :=
  let a := probe (answerBits n M p) s
  if a.1 then
    let z := select o N S M w s
    let y := z.1.run z.2.1
    (y.1,a.2+setup N M p+z.2.2+y.2)
  else (none,a.2)

def fixed (N : Input n) (S : Finset (Fin n)) (M p : ℕ) :=
  3*answerBits n M p+1+setup N M p+traffic N S M p

theorem short (o : Order (Fin n)) (N : Input n) (S : Finset (Fin n))
    (M : ℕ) (w : Rows n p) (s : Cells) (h : s.length < answerBits n M p) :
    execute o N S M w s = (none,3*s.length+1) := by
  obtain ⟨ht,hc⟩ := probe_eq (answerBits n M p) s
  simp only [execute,ht,decide_eq_true_eq,if_neg (not_le.mpr h),hc,min_eq_right h.le]

set_option maxHeartbeats 1500000 in
theorem exact_run (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (S : Finset (Fin n))
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 3 ≤ p) (s : Cells) :
    let v := winner o N S M w
    Spec N M w s v.need v.reach (fixed N S M p+bill v) (execute o N S M w s) := by
  have hg := winner_good o hn S hm hw (by omega)
  dsimp only
  by_cases h : answerBits n M p ≤ s.length
  · obtain ⟨he,hk,hv⟩ := select_spec o N S hm hw hp s h
    obtain ⟨ha,hb,hc⟩ := hg.2 (select o N S M w s).2.1
    obtain ⟨ht,hd⟩ := probe_eq (answerBits n M p) s
    simp only [execute,ht,decide_eq_true h,if_pos rfl,hd,min_eq_left h,he]
    refine ⟨ha.trans (by rw [hk.size]),fun hr => MomentRediscover.carry hk le_rfl
      (hb (hr.trans_eq hk.size.symm)),?_⟩
    rw [Nat.add_assoc _ ((winner o N S M w).run _).2]
    exact Nat.add_le_add (Nat.add_le_add_left hv _) hc
  · have hf : ¬ (winner o N S M w).need ≤ s.length :=
      fun he => h ((le_max_right _ _).trans (hg.1.trans he))
    have hc := (Nat.le_add_left _ _).trans (hg.2 s).2.2
    rw [short o N S M w s (lt_of_not_ge h)]
    exact ⟨iff_of_false (fun g => g rfl) hf,fun hr => (hf hr).elim,
      Nat.add_le_add (by unfold fixed; omega) hc⟩

end DyadicRank.MomentSep
