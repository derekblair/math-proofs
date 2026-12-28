import MathProofs.DyadicRank.MomentTailMixed

/-! Apply the rank allowance to the entire profile. The tests below
are sufficient conditions on the input. No degree survey or real
power is evaluated by the all-output template algorithm. -/
noncomputable section
namespace DyadicRank.MomentTail
open Cache.Slots.Deferred.Direct
open Finset Route Sieve.Pinned
open MomentGrid (rankScale)
variable {n r p : ℕ}

def window (n e r p : ℕ) := 2*e*r + n*rankScale r p

theorem window_of_mixed (N : Input n) (h : mixed N r ≤ n*rankScale r p) :
    walks N ≤ window n (Arena.entries N) r p :=
  (walks_mixed N r).trans (Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (arcCount_le N))) h)

theorem window_of_local (N : Input n)
    (h : ∀ x, (pinDegrees N).inCount x * (pinDegrees N).outCount x ≤
      ((pinDegrees N).inCount x + (pinDegrees N).outCount x)*r + rankScale r p) :
    walks N ≤ window n (Arena.entries N) r p := by
  apply window_of_mixed
  calc
    mixed N r ≤ ∑ _x : Fin n, rankScale r p := by
      unfold mixed
      refine sum_le_sum fun x _ => ?_
      have hx := h x
      unfold excess
      omega
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]

theorem window_of_arcs (N : Input n) (h : arcCount N ≤ rankScale r p) :
    walks N ≤ window n (Arena.entries N) r p :=
  ((walks_arcs N).trans (Nat.mul_le_mul_left n h)).trans (Nat.le_add_left _ _)

theorem window_of_scale (N : Input n) (h : n^2 ≤ rankScale r p) :
    walks N ≤ window n (Arena.entries N) r p := by
  apply window_of_arcs
  refine le_trans ?_ h
  have ha (x : Fin n) : (N x).toFinset.card ≤ n := by
    simpa only [Fintype.card_fin] using card_le_univ (N x).toFinset
  calc
    arcCount N ≤ ∑ _x : Fin n, n := sum_le_sum fun x _ => ha x
    _ = n^2 := by rw [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,sq]

end DyadicRank.MomentTail
