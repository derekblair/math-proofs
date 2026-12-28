import MathProofs.DyadicRank.MomentPeelRank
import MathProofs.DyadicRank.MomentDuoCompare
import MathProofs.DyadicRank.MomentFiveBlocks
import MathProofs.DyadicRank.MomentIslandRows

/-! Moving whole components out of the residual saves at least
their list lengths in its five-way coefficient. The block call
can pay for these lengths from the same allowance. -/
noncomputable section
namespace DyadicRank.MomentPeel
open Finset
open MomentIsland (part Closed)
open MomentFive (units)
open MomentRediscover (Blocks)
open MomentTrace (rows)
open MomentTwin (Undirected)
open Route (Input)
open Sieve.Pinned (Rows)
variable {n p : ℕ} {N : Input n} {f g : Fin n → Bool}

theorem residual_slack (o : Order (Fin n)) (M : ℕ) (w : Rows n p)
    (hc : Closed N f) (hfg : ∀ x, f x = true → g x = true) :
    units o (part N f true) M w + Arena.entries (part N g true) ≤
      units o (part N g true) M w + Arena.entries (part N f true) := by
  have h : Closed (part N g true) f :=
    fun x y hy => hc x y ((MomentIsland.mem_part N g true x y).mp hy).1
  have hl := min_le_min (MomentDuo.records_le h true) (MomentDuo.previous_le o h true M w)
  rw [nested N hfg] at hl
  unfold units
  omega

theorem residual_units (o : Order (Fin n)) (M : ℕ) (w : Rows n p)
    (hc : Closed N f) (hfg : ∀ x, f x = true → g x = true) :
    units o (part N f true) M w ≤ units o (part N g true) M w := by
  have he := MomentIsland.entries (part N g true) f
  rw [nested N hfg] at he
  have hs := residual_slack o M w hc hfg
  omega

theorem competitive (o : Order (Fin n)) (M : ℕ) (w : Rows n p)
    (hn : ∀ x, x ∉ N x) (hu : Undirected N) (hc : Closed N f)
    (hb : Blocks (rows (part N f false) univ univ)) (hfg : ∀ x, f x = true → g x = true) :
    units o (part N f false) M w + units o (part N f true) M w ≤
      units o (part N g false) M w + units o (part N g true) M w +
        n + 2*Arena.entries (part N f false) := by
  have hs := residual_slack o M w hc hfg
  have hf := MomentIsland.entries N f
  have hg := MomentIsland.entries N g
  have hl := MomentFive.block_records (MomentIsland.undirected hc hu false)
    (MomentIsland.loopless hn f false) hb
  unfold units at hs ⊢
  omega

end DyadicRank.MomentPeel
