import MathProofs.DyadicRank.MomentDensityHub

/-! Joining all components through one vertex can add one to the
rank bound on sibling cuts. Compare with the larger allowance. -/
noncomputable section
namespace DyadicRank.MomentDensity
open MomentLocal (root reduced quota)
open MomentWire (Cells answerBits)
open Route (Input)
open Sieve Sieve.Pinned
variable {n r e M : ℕ} {N : Input n} {w : Rows n 3}

theorem scale (hr : 8 ≤ r) (he : e ≤ 8*n*r^3) (hn : 1 ≤ n) :
    (r+1)*quota n e (r+1) 3 ≤ 15*(n*r^5) := by
  have hs : 8*(r+1)^2 ≤ 11*r^2 := by
    have hx := Nat.mul_le_mul_right r hr
    rw [show 8*(r+1)^2 = 8*(r*r)+16*r+8 by ring,sq]
    omega
  have ha : (r+1)*(e*(r+1)) ≤ 11*(n*r^5) := by
    calc
      _ ≤ (r+1)*(8*n*r^3*(r+1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ he)
      _ = n*r^3*(8*(r+1)^2) := by ring
      _ ≤ n*r^3*(11*r^2) := Nat.mul_le_mul_left _ hs
      _ = _ := by ring
  have hb : (r+1)*((n+1)*MomentGrid.rankScale (r+1) 3) ≤ 4*(n*r^5) := by
    have hd : r+1 ≤ 2*r := by omega
    calc
      _ ≤ (2*r)*(2*n*(2*r)^3) := Nat.mul_le_mul hd (Nat.mul_le_mul (by omega)
        ((MomentObstruction.scale_le (Nat.le_add_left 1 r) 3).trans (Nat.pow_le_pow_left hd _)))
      _ = 4*(n*r^4)*8 := by ring
      _ ≤ 4*(n*r^4)*r := Nat.mul_le_mul_left _ hr
      _ = _ := by ring
  rw [quota,Nat.mul_add (r+1)]
  omega

theorem gap (o : Order (Fin n)) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (hj : Joined N) (hn : 1 ≤ n) (hr : 8 ≤ r)
    (he : Arena.entries N ≤ 8*n*r^3) (hl : MomentDuo.Large o N M w r) :
    (r+1)*quota n (Arena.entries N) (r+1) 3 < request o N M w ∧
      ∀ s : Cells, answerBits n M 3 ≤ s.length →
        (r+1)*quota n (Arena.entries N) (r+1) 3 < (run o N M w s).2 := by
  have hx : (r+1)*quota n (Arena.entries N) (r+1) 3 < root o (reduced N M w) 3 := by
    have hp : 0 < n*r^5 := Nat.mul_pos hn (pow_pos (by omega) _)
    have ht := hl.1
    rw [Nat.mul_assoc 16] at ht
    have hu := scale hr he hn
    omega
  refine ⟨?_,fun s hs => hx.trans_le (floor o hm hw hj hl s hs)⟩
  rw [(unchanged o M w hj).2]
  obtain ⟨_,ha,hb,hc,hi⟩ := hl
  have ht := MomentFive.forced o N hw ha hb hc hi
  omega

end DyadicRank.MomentDensity
