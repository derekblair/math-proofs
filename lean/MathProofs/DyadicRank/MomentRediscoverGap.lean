import MathProofs.DyadicRank.MomentRediscoverBypass

/-! If both rectangles and the walk count lose strictly, the new
selector still sizes the keyed program after its own stack fits.
A tape too short for the stack can now refuse before that expense. -/
noncomputable section
namespace DyadicRank.MomentRediscover
open MomentLocal (quota root reduced)
open MomentWire (Cells)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p r M : ℕ}

theorem keyed (o : Order (Fin n)) (N : Input n) {w : Rows n p}
    (hw : ∀ j, small M (w j))
    (ha : root o (reduced N M w) p < walks (reduced N M w))
    (hb : root o (reduced N M w) p < (MomentFusion.plan N).volume)
    (hu : root o (reduced N M w) p < (panel (reduced N M w)).volume) :
    (root o (reduced N M w) p+1)*2 ≤ request o N M w ∧
      ∀ s : Cells, MomentPost.space o (reduced N M w) p ≤ s.length →
        root o (reduced N M w) p ≤ (run o N M w s).2 := by
  have ht : ¬ choose o N M w = true := fun h => (not_le.mpr hu)
    (((prefer_iff o N (reduced N M w) p).mp h).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hd,hc⟩ := MomentFusion.key_lower o N hw ha hb
  constructor
  · rw [request,ite_eq_right ht]
    exact hd
  · intro s hs
    rw [proceed o N w hw s hs,fallback o N w hw _ ht]
    exact (hc _).trans (Nat.le_add_left _ _)

theorem separation {e : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (he : e ≤ n*5*r^3) :
    r*quota n e r 3 < 16*n*r^5 := by
  have ht := (MomentObstruction.scale_le hr 3).trans
    (Nat.pow_le_pow_right hr (by decide : 3 ≤ 4))
  calc
    _ ≤ r*(n*5*r^3*r + 2*n*r^4) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right r he)
        (Nat.mul_le_mul (by omega) ht))
    _ = 7*(n*r^5) := by ring
    _ < 16*(n*r^5) := Nat.mul_lt_mul_of_pos_right (by decide)
      (Nat.mul_pos hn (pow_pos hr _))
    _ = _ := by ring

theorem gap (o : Order (Fin n)) (N : Input n) {w : Rows n 3}
    (hw : ∀ j, small M (w j)) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (he : Arena.entries N ≤ n*5*r^3) (hl : 16*n*r^5 ≤ root o (reduced N M w) 3)
    (ha : root o (reduced N M w) 3 < walks (reduced N M w))
    (hb : root o (reduced N M w) 3 < (MomentFusion.plan N).volume)
    (hu : root o (reduced N M w) 3 < (panel (reduced N M w)).volume) :
    r*quota n (Arena.entries N) r 3 < request o N M w ∧
      ∀ s : Cells, MomentPost.space o (reduced N M w) 3 ≤ s.length →
        r*quota n (Arena.entries N) r 3 < (run o N M w s).2 := by
  have hx := (separation hn hr he).trans_le hl
  obtain ⟨hd,hc⟩ := keyed o N hw ha hb hu
  exact ⟨by omega,fun s hs => hx.trans_le (hc s hs)⟩

end DyadicRank.MomentRediscover
