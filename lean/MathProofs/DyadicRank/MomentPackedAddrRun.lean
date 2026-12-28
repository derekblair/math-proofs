import MathProofs.DyadicRank.MomentPackedAddrLoop
import MathProofs.DyadicRank.MomentPackedRun

/-! The solver receives the winning colour and tape from the addressed
loop. In the cost observation, fee covers the original probes and value
arithmetic. Add only the cursor columns, and only after admission. -/
noncomputable section
namespace DyadicRank.MomentPacked.Cursor
open Batch (bits)
open MomentDensity (units request boundary)
open MomentTrial (base)
open MomentWire (Cells answerBits probe probe_eq)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M z : ℕ} {N : Input n} {o : Order (Fin n)} {w : Rows n p}

def execute (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) :
    MomentChoice.Reply n M p :=
  let a := probe (answerBits n M p) s
  if a.1 then
    let t := trial o N M w s
    let y := MomentPeel.route o N M w t.1.1.1 t.1.2.1
    (y.1,a.2+rest N M p+(fee N p+t.1.2.2)+y.2+t.2.2)
  else (none,a.2)

set_option maxHeartbeats 1000000 in
theorem execute_eq (o : Order (Fin n)) (N : Input n) (w : Rows n p)
    (hm : 1 ≤ M) (hp : 3 ≤ p) (s : Cells) :
    let x := run o N M w s
    ∃ d ≤ base N*surcharge (bits n) p, execute o N M w s = (x.1,x.2+d) := by
  have ht := (probe_eq (answerBits n M p) s).1
  by_cases h : answerBits n M p ≤ s.length
  · have ha : limit (room n p) n ≤ s.toArray.size := by
      simpa using (fits n hm hp).trans h
    have he := (trial_bill o N M w s ha).1
    have hc := (prepare_spec N ha).2.2
    refine ⟨_,trial_le o N M w s ha,?_⟩
    simp only [execute,run,ht,decide_eq_true h,ite_eq_left rfl,he,select,hc,
      fee,probesAll,columnsAll]
  · refine ⟨0,Nat.zero_le _,?_⟩
    simp only [execute,run,ht,decide_eq_true_eq,ite_eq_right h,Nat.add_zero]

def fullRate (h u p : ℕ) := rate h u p+surcharge h p

theorem priced (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (hp : 3 ≤ p) (hz : units o N M w ≤ z) (s : Cells) :
    MomentDuo.Spec N M w s (request o N M w) (boundary o N M w)
      (z*fullRate (bits n) (bits M) p) (execute o N M w s) := by
  obtain ⟨d,hd,he⟩ := execute_eq o N w hm hp s
  obtain ⟨ha,hb,hc⟩ := MomentPacked.priced hn hm hw hp hz s
  have ht : base N ≤ z := (Nat.le_add_right _ _).trans hz
  rw [he,fullRate,Nat.mul_add z]
  refine ⟨ha,hb,?_⟩
  change (run o N M w s).2+d+request o N M w ≤ _
  rw [Nat.add_right_comm]
  exact Nat.add_le_add hc (hd.trans (Nat.mul_le_mul_right _ ht))

end DyadicRank.MomentPacked.Cursor
