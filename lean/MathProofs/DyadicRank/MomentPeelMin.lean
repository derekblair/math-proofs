import MathProofs.DyadicRank.MomentPeelRun
import MathProofs.DyadicRank.MomentPeelRankCounts

/-! The automatic second side minimizes every residual cut rank
and its entire five-way coefficient among eligible colourings.
The first side costs at most a linear term. -/
noncomputable section
namespace DyadicRank.MomentPeel
open MomentIsland (part)
open MomentTwin (Undirected)
open Route (Input)
open Sieve.Pinned (Rows)
open Sparse (host)
variable {n p d : ℕ} {N : Input n} {f : Fin n → Bool}

theorem optimal_rank (o : Order (Fin n)) (hu : Undirected N) :
    bounded (host (side N true)) d (depth o) o.vertices ↔
      ∃ g, Eligible N g ∧ bounded (host (part N g true)) d (depth o) o.vertices :=
  ⟨fun h => ⟨colour N,eligible hu,h⟩,fun ⟨_,hf,h⟩ => residual_rank (residual hu hf) h⟩

theorem optimal_units (o : Order (Fin n)) (M : ℕ) (w : Rows n p) (hu : Undirected N)
    (hf : Eligible N f) :
    MomentFive.units o (side N true) M w ≤ MomentFive.units o (part N f true) M w :=
  residual_units o M w (closed hu) (residual hu hf)

theorem compete (o : Order (Fin n)) (M : ℕ) (w : Rows n p) (hn : ∀ x, x ∉ N x)
    (hu : Undirected N) (hf : Eligible N f) :
    units o N M w ≤ splitCost o N M w f + n + 2*Arena.entries (side N false) :=
  (split_le o M w (closed hu)).trans
    (competitive o M w hn hu (closed hu) (peeled hu) (residual hu hf))

theorem triple (o : Order (Fin n)) (M : ℕ) (w : Rows n p) (hn : ∀ x, x ∉ N x)
    (hu : Undirected N) (hf : Eligible N f) :
    units o N M w ≤ 3*splitCost o N M w f := by
  refine (compete o M w hn hu hf).trans ?_
  have he := MomentIsland.entries N f
  have ha : Arena.entries (side N false) + Arena.entries (side N true) = Arena.entries N :=
    MomentIsland.entries N (colour N)
  unfold splitCost MomentFive.units
  omega

theorem witness (o : Order (Fin n)) (M : ℕ) (w : Rows n p) (hn : ∀ x, x ∉ N x)
    (hu : Undirected N) (hf : Eligible N f) {a : ℕ}
    (ha : MomentFive.units o (part N f true) M w ≤ n+1+Arena.entries (part N f true)+a) :
    units o N M w ≤ 3*n+2+Arena.entries N+2*Arena.entries (side N false)+a := by
  refine (split_le o M w (closed hu)).trans ?_
  have hs := residual_slack o M w (closed hu) (residual hu hf)
  have he := MomentIsland.entries N (colour N)
  have hl := MomentFive.block_records (MomentIsland.undirected (closed hu) hu false)
    (MomentIsland.loopless hn (colour N) false) (peeled hu)
  unfold side splitCost
  unfold MomentFive.units at ha hs ⊢
  omega

end DyadicRank.MomentPeel
