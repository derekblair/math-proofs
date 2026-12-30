import MathProofs.DyadicRank.StoredChoiceScan

/-! The canonical return slots have the same column counts as the
typed program. Keep the earlier uniform two-bit tag allowance. -/
noncomputable section
namespace DyadicRank.StoredChoice
open StoredJet (Program)
open StoredPulse (Event columns columns_append columns_gates gates bound)
open StoredSink (ports labels)
open Batch (bits)
variable {n p L : ℕ} {es : List (Event n p)} {P : Program n p}

set_option maxHeartbeats 800000 in
theorem Emits.measure (h : Emits es P) (w : ℕ) :
    es.length ≤ 3*P.code.length ∧
    columns w es ≤ 2*P.code.length*w + labels P.code*(w+1) := by
  induction h with
  | leaf P =>
    rw [columns_gates,gates,List.length_map]
    exact ⟨by omega,Nat.le_add_left _ _⟩
  | plus _ _ hl hr =>
    constructor
    · simp only [addTail,StoredPad.plus,List.length_append,gates,StoredBuild.Block.move,
        List.length_map,List.length_cons,List.length_nil]
      omega
    · simp only [addTail,columns_append,columns_gates,columns,StoredPad.plus,
        StoredSink.Links.append,StoredSink.Links.route,labels,ports,
        List.length_append,List.length_cons,List.length_nil]
      simp only [StoredBuild.Block.move,List.length_map]
      nlinarith only [hl.2,hr.2]
  | minus _ hl =>
    constructor
    · simp only [negTail,StoredPad.minus,List.length_append,gates,StoredBuild.Block.move,
        List.length_map,List.length_cons,List.length_nil]
      omega
    · simp only [negTail,columns_append,columns_gates,StoredPad.minus,
        StoredSink.Links.append,StoredSink.Links.route,labels,ports,
        List.length_append,List.length_cons,List.length_nil]
      simp only [StoredBuild.Block.move,List.length_map]
      nlinarith only [hl.2,Nat.zero_le w]

def cost (k : ℕ) (es : List (Event n p)) :=
  columns (bits k) es + 2*(es.length+1)

theorem Emits.cost_le (h : Emits es P) (hl : P.code.length ≤ L) (hk : P.k+1 ≤ L) :
    cost P.k es ≤ bound L := by
  obtain ⟨he,hc⟩ := h.measure (bits P.k)
  have hb := Batch.bits_mono (show P.k ≤ L by omega)
  rw [cost,bound,StoredOffset.allowance]
  refine Nat.add_le_add (hc.trans (Nat.add_le_add ?_ ?_)) (by omega)
  · exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hl) hb
  · exact Nat.mul_le_mul ((StoredSink.labels_le P.code).trans (Nat.mul_le_mul_right 3 hl))
      (Nat.succ_le_succ hb)

end DyadicRank.StoredChoice
