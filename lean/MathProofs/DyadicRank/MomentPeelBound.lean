import MathProofs.DyadicRank.MomentPeelMin
import MathProofs.DyadicRank.MomentPeelCover
import MathProofs.DyadicRank.MomentShelterUnits

/-! Price a proposed residual, even though it is never constructed
by the algorithm. The actual block side can be strictly larger
than the one used to make this certificate. -/
noncomputable section
namespace DyadicRank.MomentPeel
open MomentIsland (part)
open MomentLocal (letters reduced root)
open MomentTwin (Undirected)
open Route (Input)
open Sieve.Pinned (Rows)
variable {n p a z : ℕ} {N : Input n} {f : Fin n → Bool} {o : Order (Fin n)}

theorem estimate (M : ℕ) (w : Rows n p) (hn : ∀ x, x ∉ N x)
    (hu : Undirected N) (hf : Eligible N f)
    (hc : Cover (part N f true) (2+p) z (depth o) o.vertices a)
    (ht : ∀ u q, letters (part N f true) u ≤ 2*q+1 →
      letters (reduced (part N f true) M w) u ≤ z*q+1) :
    units o N M w ≤ 3*n+2+3*Arena.entries N+a := by
  have hr : root o (reduced (part N f true) M w) p ≤ a := covered hc ht
  have he : Arena.entries (side N false) + Arena.entries (side N true) = Arena.entries N :=
    MomentIsland.entries N (colour N)
  exact (witness o M w hn hu hf ((MomentShelter.units_root o _ M w).trans
    (Nat.add_le_add_left hr _))).trans (by omega)

theorem filtered_bound (M : ℕ) (w : Rows n p) (hn : ∀ x, x ∉ N x)
    (hu : Undirected N) (hf : Eligible N f)
    (hc : Cover (part N f true) (2+p) 6 (depth o) o.vertices a) :
    units o N M w ≤ 3*n+2+3*Arena.entries N+a := by
  refine estimate M w hn hu hf hc ?_
  intro u q h
  let R := part N f true
  have ht := MomentTransfer.letters_bound (MomentPrune.selected R M w) R u
  unfold R at ht
  unfold reduced
  omega

theorem unchanged_bound (M : ℕ) (w : Rows n p) (hn : ∀ x, x ∉ N x)
    (hu : Undirected N) (hf : Eligible N f)
    (hc : Cover (part N f true) (2+p) 2 (depth o) o.vertices a)
    (he : reduced (part N f true) M w = part N f true) :
    units o N M w ≤ 3*n+2+3*Arena.entries N+a := by
  refine estimate M w hn hu hf hc ?_
  rw [he]
  exact fun _ _ h => h

end DyadicRank.MomentPeel
