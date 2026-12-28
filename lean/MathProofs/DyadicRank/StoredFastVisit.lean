import MathProofs.DyadicRank.StoredFastTree
import MathProofs.DyadicRank.StoredPivotField

/-! Descend with the exact outgoing ranks. All collision leaves
use the same cap R, even when only a few paths remain. -/
noncomputable section
namespace DyadicRank.StoredFast
open Finset StoredCut
variable {I : Type} {n p b h q r R : ℕ} [Fact q.Prime] {N : Fin n → List (Fin n)}

set_option maxHeartbeats 2000000 in
theorem visit (hq : q ≤ 2^b) (ho : (16 : ZMod q) ≠ 0)
    (hr : 1 ≤ R) (hp : 3 ≤ p) (u v : Fin n → RingAt I q)
    (hu : ∀ x, Can ∅ 0 (u x)) (hv : ∀ y, Can ∅ 0 (v y))
    (zs : List (Fin n → RingAt I q)) (hl : zs.length ≤ p) (hz : ∀ z ∈ zs, ∀ x, Can ∅ h (z x))
    (d : ℕ) (vs : List (Fin n)) (k : ℕ) (hn : vs.Nodup) (hd : vs.length ≤ 2^d)
    (ha : bounded (Sparse.host N) r d vs) (hk : k+(d+1)*r+1 ≤ R)
    (he : Outside N (4*b+1) h k vs.toFinset zs) :
    Can ∅ (work p R b d vs.length (∑ x ∈ vs.toFinset, price N (4*b+1) h x))
      (rect (summand N u v zs) vs.toFinset vs.toFinset) := by
  induction d generalizing vs k with
  | zero =>
    have hs := vs.toFinset_card_le.trans (show vs.length ≤ 1 by simpa using hd)
    have h0 : rect (summand N u v zs) vs.toFinset vs.toFinset = 0 := by
      refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
      simp [summand,card_le_one.mp hs x hx y hy]
    rw [h0]
    apply (StoredCut.zero _).raise
    have ht : 1 ≤ MomentGrid.rankScale R p*rate p b :=
      Nat.mul_pos (MomentGrid.scale_pos hr hp) (by unfold rate; omega)
    simp only [work,treeCost,mul_zero,zero_mul,zero_add,pow_zero,mul_one]
    omega
  | succ d ih =>
    obtain ⟨hnl,hnr,hj⟩ := shores hn
    have hlow := StoredPivot.field_low I hq N (left vs).toFinset (right vs).toFinset
    have hrev := StoredPivot.field_low I hq N (right vs).toFinset (left vs).toFinset
    obtain ⟨hi,hj',hal,har⟩ := Sparse.split_bounds ha
    obtain ⟨hx,hy,h₁,h₂⟩ := widths hi hj' hk
    rw [pow_succ] at hd
    have hdl : (left vs).length ≤ 2^d := by simp only [left,List.length_take]; omega
    have hdr : (right vs).length ≤ 2^d := by simp only [right,List.length_drop]; omega
    rw [Hier.partition vs] at he
    have her := he
    rw [union_comm] at her
    have hL := ih _ _ hnl hdl hal hx (descend hj hlow hz he)
    have hR := ih _ _ hnr hdr har hy (descend hj.symm hrev hz her)
    have hX := orientation hq ho hj u v hu hv zs hl hr hp (N := N)
      (c := price N (4*b+1) h) (fun z hm => (across hj hlow hz he z hm).widen
        ((Nat.le_succ _).trans h₁))
    have hY := orientation hq ho hj.symm u v hu hv zs hl hr hp (N := N)
      (c := price N (4*b+1) h) (fun z hm => (across hj.symm hrev hz her z hm).widen
        ((Nat.le_succ _).trans h₂))
    rw [split_rect _ vs hn,Hier.partition vs,sum_union hj,← sizes vs hn]
    rw [← List.toFinset_card_of_nodup hnl] at hL
    rw [← List.toFinset_card_of_nodup hnr] at hR
    exact (((hL.add hR).add hX).add hY).raise (work_step _ _ _ _ _ _ _ _ hr hp)

end DyadicRank.StoredFast
