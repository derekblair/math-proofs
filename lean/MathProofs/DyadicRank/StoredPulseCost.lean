import MathProofs.DyadicRank.StoredPulseCount
import MathProofs.DyadicRank.StoredOffsetPlan

/-! Two control bits distinguish up, down, gate and end. Charge
them even for the final end marker. Label arithmetic reserves the
scratch case also for site labels. -/
noncomputable section
namespace DyadicRank.StoredPulse
open Batch (bits)
open StoredJet (Program)
open StoredOffset (Tree allowance root)
open StoredSink (ports labels)
variable {n p L : ℕ} {P : Program n p}

theorem columns_eq (v : Tree P) (w : ℕ) :
    columns w (script v) = 2*sums v*w + labels P.code*(w+1) := by
  induction v with
  | leaf _ => simp only [script,columns_gates,sums,Nat.mul_zero,Nat.zero_mul,Nat.zero_add]
  | plus l r hl hr =>
    simp only [script,columns_append,columns_gates,columns,hl,hr,sums,StoredPad.plus,
      StoredSink.Links.append,StoredSink.Links.route,labels,ports]
    ring
  | minus l hl =>
    simp only [script,columns_append,columns_gates,hl,sums,StoredPad.minus,
      StoredSink.Links.append,StoredSink.Links.route,labels,ports]
    ring

def overhead (v : Tree P) :=
  columns (bits P.k) (script v) + 2*((script v).length+1)

def bound (L : ℕ) := allowance L + 2*(3*L+1)

theorem overhead_le (v : Tree P) (hl : P.code.length ≤ L) (hk : P.k+1 ≤ L) :
    overhead v ≤ bound L := by
  have hu := sums_le v
  have hv := v.pushes_le
  have ht : columns (bits P.k) (script v) ≤ v.cost (root P.k) := by
    rw [columns_eq,Tree.cost_eq]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hu) _
  rw [overhead,bound,length_eq]
  exact Nat.add_le_add (ht.trans (v.cost_le hl hk)) (by omega)

theorem saving (h : 4 ≤ L) : bound L < StoredOffset.bound L := by
  have hb : 3 ≤ bits L := by
    by_contra! he
    have ht : L < 4 := (Batch.lt_two_pow L).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : bits L ≤ 2))
    omega
  have ht := Nat.mul_le_mul_left (3*L) hb
  rw [bound,StoredOffset.bound]
  omega

end DyadicRank.StoredPulse
