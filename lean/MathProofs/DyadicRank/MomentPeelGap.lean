import MathProofs.DyadicRank.MomentPeelObstruction
import MathProofs.DyadicRank.MomentDuoGap

/-! The three-part replacement in the written example increases
the incidence allowance. The hypotheses about actual counts
remain explicit, as does the local obstruction at each row. -/
noncomputable section
namespace DyadicRank.MomentPeel
open MomentLocal (quota reduced root)
open Route (Input)
open Sieve.Pinned
variable {n e r M : ℕ} {N : Input n} {w : Rows n 3}

theorem scale (hr : 8 ≤ r) (he : e ≤ n*(7*r^3+1)) (hn : 1 ≤ n) :
    r*quota n e r 3 ≤ 8*(n*r^5) := by
  have hp : 1 ≤ r := by omega
  have hx := Nat.mul_le_mul_left n (Nat.pow_le_pow_right hp (by decide : 2 ≤ 4))
  have hy : 8*(n*r^4) ≤ n*r^5 :=
    (Nat.mul_le_mul_right (n*r^4) hr).trans_eq (by ring)
  calc
    _ ≤ r*(n*(7*r^3+1)*r + 2*n*r^3) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ he)
        (Nat.mul_le_mul (by omega) (MomentObstruction.scale_le hp 3)))
    _ = 7*(n*r^5) + n*r^2 + 2*(n*r^4) := by ring
    _ ≤ 8*(n*r^5) := by omega

theorem gap (o : Order (Fin n)) (hw : ∀ j, Sieve.small M (w j))
    (h : Blocked N) (hn : 1 ≤ n) (hr : 8 ≤ r) (he : Arena.entries N ≤ n*(7*r^3+1))
    (hg : MomentDuo.Large o N M w r) :
    r*quota n (Arena.entries N) r 3 < request o N M w ∧
      ∀ s : MomentWire.Cells, max (space n) (MomentResident.space o (reduced N M w) 3) ≤ s.length →
        r*quota n (Arena.entries N) r 3 < (run o N M w s).2 := by
  obtain ⟨hl,ha,hb,hc,hi⟩ := hg
  have ht : r*quota n (Arena.entries N) r 3 < root o (reduced N M w) 3 := by
    have hz : 0 < n*r^5 := Nat.mul_pos hn (pow_pos (by omega) _)
    have hs := scale hr he hn
    rw [Nat.mul_assoc 16] at hl
    omega
  rw [(unchanged o M w h).2]
  have hd := MomentFive.forced o N hw ha hb hc hi
  refine ⟨by omega,fun s hs => ?_⟩
  exact ht.trans_le ((min_eq_right hi.le).ge.trans (charged o hw h ha hb hc s hs))

end DyadicRank.MomentPeel
