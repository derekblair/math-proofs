import MathProofs.DyadicRank.MomentDuoGap

/-! Swapping the two central quarters puts the large split at the
root. The numerical assumptions below concern this ordering of
the staircase family, not the general rank hypothesis. -/
noncomputable section
namespace DyadicRank.MomentDuo
open MomentIsland (side test)
open MomentLocal (quota reduced root)
open MomentResident (space)
open MomentWire (Cells)
open Route (Input)
open Sieve.Pinned
variable {n r M : ℕ} {N : Input n} {w : Rows n 3}

theorem reordered (o : Order (Fin n)) (hw : ∀ j, Sieve.small M (w j)) (hn : 1 ≤ n)
    (hr : 2^23 ≤ r) (he : Arena.entries N ≤ n*(6*r^3+1))
    (ht : ¬ test N (side o) = true)
    (hl : 16*n*r^5 ≤ root o (reduced N M w) 3)
    (hu : root o (reduced N M w) 3 ≤ 3^14*(n*r^5))
    (hx : n*r^6 ≤ MomentFive.records N) (hy : n*r^6 ≤ walks (reduced N M w))
    (ha : n*r^6 ≤ (MomentFusion.plan N).volume)
    (hb : n*r^6 ≤ (MomentRediscover.panel (reduced N M w)).volume) :
    r*quota n (Arena.entries N) r 3 < request o N M w ∧
      ∀ s : Cells, space o (reduced N M w) 3 ≤ s.length →
        r*quota n (Arena.entries N) r 3 < (run o N M w s).2 := by
  have hh : 8 ≤ r := le_trans (by decide : 8 ≤ (2:ℕ)^23) hr
  have hc : 3^14 < r := lt_of_lt_of_le (by decide : 3^14 < (2:ℕ)^23) hr
  have hk : root o (reduced N M w) 3 < n*r^6 := by
    have hz : 0 < n*r^5 := Nat.mul_pos hn (pow_pos (by omega) _)
    exact hu.trans_lt ((Nat.mul_lt_mul_of_pos_right hc hz).trans_eq (by ring))
  exact crossing o hw hn hh he
    ⟨hl,hk.trans_le hy,hk.trans_le ha,hk.trans_le hb,hk.trans_le hx⟩ ht

end DyadicRank.MomentDuo
