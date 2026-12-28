import MathProofs.DyadicRank.MomentDuoHalf
import MathProofs.DyadicRank.MomentFiveGap

/-! Contrast the two meters on the same count hypotheses. The
separation is between the old charge and the new coefficient,
before the new rate. A nonblank root preserves the old floor. -/
noncomputable section
namespace DyadicRank.MomentDuo
open MomentIsland (side test)
open MomentLocal (quota reduced root)
open MomentResident (space)
open MomentWire (Cells)
open Route (Input)
open Sieve Sieve.Pinned
variable {n r M : ℕ} {N : Input n} {w : Rows n 3}

def Large (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n 3) (r : ℕ) :=
  let G := reduced N M w
  let R := root o G 3
  16*n*r^5 ≤ R ∧ R < walks G ∧ R < (MomentFusion.plan N).volume ∧
    R < (MomentRediscover.panel G).volume ∧ R < MomentFive.records N

theorem old (o : Order (Fin n)) (hw : ∀ j, small M (w j)) (hn : 1 ≤ n) (hr : 8 ≤ r)
    (he : Arena.entries N ≤ n*(6*r^3+1)) (h : Large o N M w r) :
    r*quota n (Arena.entries N) r 3 < MomentFive.request o N M w ∧
    ∀ s : Cells, space o (reduced N M w) 3 ≤ s.length →
      r*quota n (Arena.entries N) r 3 < (MomentFive.run o N M w s).2 := by
  obtain ⟨hl,ha,hb,hu,hi⟩ := h
  have hs := MomentFive.separation hr he hn
  have ht : r*quota n (Arena.entries N) r 3 < root o (reduced N M w) 3 := by
    have hz : 0 < n*r^5 := Nat.mul_pos hn (pow_pos (by omega) _)
    rw [Nat.mul_assoc 7] at hs
    rw [Nat.mul_assoc 16] at hl
    omega
  have hc := MomentFive.forced o N hw ha hb hu hi
  refine ⟨by omega,fun s hfit => ?_⟩
  exact ht.trans_le ((min_eq_right hi.le).ge.trans (MomentFive.floor o N hw ha hb hu s hfit))

theorem bypass (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (h : Separate o N 1)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hv : Live o N w) (hr : 32 ≤ r)
    (he : Arena.entries N = n*(6*r^3+1)) (hd : 2^depth o = n) (hg : Large o N M w r) :
    r*units o N M w < MomentFive.request o N M w ∧
      ∀ s : Cells, Priced o N M w s (quota n (Arena.entries N) r 3) := by
  have hz : 1 ≤ n := (show 0 < 2^depth o by positivity).trans_eq hd
  have hu : units o N M w ≤ quota n (Arena.entries N) r 3 :=
    (stair_units hn h hw hv hr he.ge hd).trans (Nat.le_add_right _ _)
  exact ⟨(Nat.mul_le_mul_left _ hu).trans_lt (old o hw hz (by omega) he.le hg).1,
    stair hn h hm hw hv hr he.ge hd⟩

theorem crossing (o : Order (Fin n)) (hw : ∀ j, small M (w j)) (hn : 1 ≤ n) (hr : 8 ≤ r)
    (he : Arena.entries N ≤ n*(6*r^3+1)) (hg : Large o N M w r)
    (ht : ¬ test N (side o) = true) :
    r*quota n (Arena.entries N) r 3 < request o N M w ∧
      ∀ s : Cells, space o (reduced N M w) 3 ≤ s.length →
        r*quota n (Arena.entries N) r 3 < (run o N M w s).2 := by
  obtain ⟨ha,hb⟩ := old o hw hn hr he hg
  rw [request,ite_eq_right ht]
  refine ⟨ha,fun s hs => ?_⟩
  change _ < (route o N M w (side o) s).2 + front o N 3
  rw [route,ite_eq_right ht]
  exact (hb s hs).trans_le (Nat.le_add_right _ _)

end DyadicRank.MomentDuo
