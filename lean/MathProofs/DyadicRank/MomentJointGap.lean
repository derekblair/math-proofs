import MathProofs.DyadicRank.MomentJointLimit

/-! Keep the two extra units of rank when comparing against
the target, even if the two changed rows agree at the root. -/
noncomputable section
namespace DyadicRank.MomentJoint
open MomentLocal (quota reduced root)
open MomentWire (Cells answerBits)
open Route (Input)
open Sieve Sieve.Pinned
variable {n r e M : ℕ} {N : Input n} {w : Rows n 3}

theorem scale (hr : 16 ≤ r) (he : e ≤ 8*n*r^3) (hn : 1 ≤ n) :
    (r+2)*quota n e (r+2) 3 ≤ 15*(n*r^5) := by
  have hs : 8*(r+2)^2 ≤ 11*r^2 := by
    have hx := Nat.mul_le_mul_right r hr
    rw [show 8*(r+2)^2 = 8*(r*r)+32*r+32 by ring,sq]
    omega
  have ha : (r+2)*(e*(r+2)) ≤ 11*(n*r^5) := by
    calc
      _ ≤ (r+2)*(8*n*r^3*(r+2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ he)
      _ = n*r^3*(8*(r+2)^2) := by ring
      _ ≤ n*r^3*(11*r^2) := Nat.mul_le_mul_left _ hs
      _ = _ := by ring
  have hb : (r+2)*((n+1)*MomentGrid.rankScale (r+2) 3) ≤ 4*(n*r^5) := by
    have hd : r+2 ≤ 2*r := by omega
    calc
      _ ≤ (2*r)*(2*n*(2*r)^3) := Nat.mul_le_mul hd (Nat.mul_le_mul (by omega)
        ((MomentObstruction.scale_le (by omega : 1 ≤ r+2) 3).trans (Nat.pow_le_pow_left hd _)))
      _ = 4*(n*r^4)*8 := by ring
      _ ≤ 4*(n*r^4)*r := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  rw [quota,Nat.mul_add (r+2)]
  omega

set_option maxHeartbeats 1500000 in
theorem floor (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M)
    (hw : ∀ j, small M (w j)) (ht : Two N) (hl : MomentDuo.Large o N M w r)
    (s : Cells) (hs : answerBits n M 3 ≤ s.length) :
    root o (reduced N M w) 3 ≤ (execute o N M w s).2 := by
  cases h : findHub N with
  | none =>
    obtain ⟨x,_,_,hx,_⟩ := ht
    exact ((missing hn).mp h x hx).elim
  | some u =>
    obtain ⟨v,hv,he⟩ := second ht u
    obtain ⟨_,ha,hb,hc,hi⟩ := hl
    obtain ⟨hz,hk,_⟩ := select_spec o N u w hm hw le_rfl s hs
    have htape := ((MomentResident.overlay o (reduced N M w) hm (by decide : 0 < 3)).trans hs).trans_eq
      hk.size.symm
    have hf := MomentFive.floor o N hw ha hb hc (select o N u M w s).2.1 htape
    rw [min_eq_right hi.le] at hf
    simp only [execute,h,run,(MomentWire.probe_eq (answerBits n M 3) s).1,
      decide_eq_true hs,ite_eq_left rfl,hz,rival hn hv he o M w,route]
    exact hf.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

theorem gap (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (ht : Two N) (hr : 16 ≤ r) (he : Arena.entries N ≤ 8*n*r^3) (hl : MomentDuo.Large o N M w r) :
    (r+2)*quota n (Arena.entries N) (r+2) 3 < demand o N M w ∧
      ∀ s : Cells, answerBits n M 3 ≤ s.length →
        (r+2)*quota n (Arena.entries N) (r+2) 3 < (execute o N M w s).2 := by
  have hn' : 1 ≤ n := by
    obtain ⟨x,_⟩ := ht
    exact Nat.succ_le_of_lt (Nat.zero_lt_of_lt x.isLt)
  have hx : (r+2)*quota n (Arena.entries N) (r+2) 3 < root o (reduced N M w) 3 := by
    have hp : 0 < n*r^5 := Nat.mul_pos hn' (pow_pos (by omega) _)
    have hb := hl.1
    rw [Nat.mul_assoc 16] at hb
    have hu := scale hr he hn'
    omega
  refine ⟨?_,fun s hs => hx.trans_le (floor o hn hm hw ht hl s hs)⟩
  rw [(unchanged hn ht o M w).2]
  obtain ⟨_,ha,hb,hc,hi⟩ := hl
  have hbnd := MomentFive.forced o N hw ha hb hc hi
  omega

end DyadicRank.MomentJoint
