import MathProofs.DyadicRank.MomentPeelQuarters
import MathProofs.DyadicRank.MomentDuoOrder

/-! Recover the half-tree thresholds even when the old root
test sees a high-rank crossing. The colouring f is existential
data for the estimate and never appears in the call. -/
noncomputable section
namespace DyadicRank.MomentPeel
open MomentIsland (part)
open MomentLocal (reduced quota)
open MomentTwin (Undirected)
open MomentWire (Cells)
open Route (Input)
open Sieve Sieve.Pinned
variable {n h M r : ℕ} {o : Order (Fin n)} {N : Input n} {f : Fin n → Bool} {w : Rows n 3}

theorem stair (hn : ∀ x, x ∉ N x) (hu : Undirected N) (hf : Eligible N f)
    (hs : Quarters (part N f true) 1 h o.vertices) (hd : depth o = h+2) (ht : 2^depth o = n)
    (hr : 512 ≤ r) (he : n*(6*r^3+1) ≤ Arena.entries N) (M : ℕ) (w : Rows n 3) :
    units o N M w ≤ Arena.entries N*r := by
  have hc := quarter_cost 6 339111536425 hs hd ht (by decide)
  have hz : 1 ≤ n := (show 0 < 2^depth o by positivity).trans_eq ht
  exact (filtered_bound M w hn hu hf hc).trans
    (MomentDuo.pay hz (by decide : 3 ≤ 512) hr he (by decide))

theorem stair_unchanged (hn : ∀ x, x ∉ N x) (hu : Undirected N) (hf : Eligible N f)
    (hs : Quarters (part N f true) 1 h o.vertices) (hd : depth o = h+2) (ht : 2^depth o = n)
    (hr : 32 ≤ r) (he : n*(6*r^3+1) ≤ Arena.entries N)
    (hg : reduced (part N f true) M w = part N f true) :
    units o N M w ≤ Arena.entries N*r := by
  have hc := quarter_cost 2 2391485 hs hd ht (by decide)
  have hz : 1 ≤ n := (show 0 < 2^depth o by positivity).trans_eq ht
  exact (unchanged_bound M w hn hu hf hc hg).trans
    (MomentDuo.pay hz (by decide : 3 ≤ 32) hr he (by decide))

theorem bypass (hn : ∀ x, x ∉ N x) (hu : Undirected N) (hf : Eligible N f)
    (hs : Quarters (part N f true) 1 h o.vertices) (hd : depth o = h+2) (ht : 2^depth o = n)
    (hr : 512 ≤ r) (he : Arena.entries N = n*(6*r^3+1))
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (hg : MomentDuo.Large o N M w r) (hx : ¬ MomentIsland.test N (MomentIsland.side o) = true) :
    r*units o N M w < MomentDuo.request o N M w ∧
      ∀ s : Cells, Priced o N M w s (Arena.entries N*r) := by
  have hz : 1 ≤ n := (show 0 < 2^depth o by positivity).trans_eq ht
  have ha := stair hn hu hf hs hd ht hr he.ge M w
  have hb : units o N M w ≤ quota n (Arena.entries N) r 3 := ha.trans (Nat.le_add_right _ _)
  exact ⟨(Nat.mul_le_mul_left _ hb).trans_lt
    (MomentDuo.crossing o hw hz (by omega) he.le hg hx).1,priced hn hm hw (by decide) ha⟩

end DyadicRank.MomentPeel
