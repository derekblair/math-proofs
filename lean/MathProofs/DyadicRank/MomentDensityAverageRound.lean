import MathProofs.DyadicRank.MomentDensityRank

/-! Round a positive cutoff up to the first dyadic trial at least
as large. The margin in this rounding covers the raw occurrences,
including arbitrary repetitions. -/
noncomputable section
namespace DyadicRank.MomentDensity
open Batch (bits)
open Cache.Slots.Deferred.Direct (arcCount arcCount_le)
open MomentIsland (part)
open MomentScout (score)
open MomentTrial (Colour)
open Route (Input)
open Sieve.Pinned (Rows)
variable {n p j d r c : ℕ} {N : Input n} {f : Colour n}

theorem power_test (o : Order (Fin n)) (M : ℕ) (w : Rows n p) (hf : Eligible N (2^j) f) :
    units o N M w ≤ 2*(n+1)+(1+3*2^j)*Arena.entries N + score o (part N f true) M w := by
  rw [Nat.add_mul 1 (3*2^j),Nat.one_mul,← Nat.add_assoc (2*(n+1))]
  by_cases hj : j ≤ bits n
  · refine (tested o M w hj hf).trans ?_
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ (arcCount_le N)) _) _
  · have hn : n < 2^j := (Batch.lt_two_pow n).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_ge hj))
    have ha := (MomentTail.by_degree N (d := n)
      (fun x => by simpa only [Fintype.card_fin] using Finset.card_le_univ (N x).toFinset)).1
    have hs : score o N M w ≤ arcCount N*n := (MomentScout.walks_le o N M w).trans
      ((MomentPrune.walks_le (MomentPrune.selected N M w) N).trans ha)
    rw [Nat.mul_comm (arcCount N) n] at hs
    have he := hs.trans (Nat.mul_le_mul (show n ≤ 3*2^j by omega) (arcCount_le N))
    refine (no_loss o N M w).trans ?_
    rw [MomentScout.units_eq]
    omega

theorem ceiling_price (hd : 1 ≤ d) : 1+3*2^bits (d-1) ≤ 6*d := by
  by_cases h : d = 1
  · subst d
    decide
  · have ht := rounded (d := d-1) (by omega)
    omega

theorem rounded_limit (o : Order (Fin n)) (M : ℕ) (w : Rows n p)
    (hd : 1 ≤ d) (hf : Eligible N d f) (hc : d ≤ c*r) :
    units o N M w ≤ 2*(n+1)+6*c*(Arena.entries N*r) + score o (part N f true) M w := by
  have hl : d ≤ 2^bits (d-1) := by
    have := Batch.lt_two_pow (d-1)
    omega
  refine (power_test o M w (raise_limit hf hl)).trans ?_
  refine Nat.add_le_add_right (Nat.add_le_add_left ?_ _) _
  calc
    _ ≤ 6*(c*r)*Arena.entries N :=
      Nat.mul_le_mul_right _ ((ceiling_price hd).trans (Nat.mul_le_mul_left 6 hc))
    _ = _ := by ring

theorem positive_factor (hd : 1 ≤ d) (hc : d ≤ c*r) : 1 ≤ c := by
  by_cases h : c = 0
  · rw [h,Nat.zero_mul] at hc
    omega
  · omega

end DyadicRank.MomentDensity
