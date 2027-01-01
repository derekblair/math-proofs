import MathProofs.DyadicRank.MomentIsland
import MathProofs.DyadicRank.MomentLocalFilter

/-! In a closed colour all incoming sources and outgoing rows stay
unchanged. The three role tests therefore keep precisely the same
raw occurrences, without any assumption on weight magnitudes. -/
noncomputable section
namespace DyadicRank.MomentIsland
open Cache.Slots.Deferred.Direct
open Finset
open MomentLocal (reduced)
open MomentPrune (masks selected prune mem_prune keep keep_iff)
open Route (Input)
open Sieve.Pinned (Rows sources)
variable {n p : ℕ} {N : Input n} {f : Fin n → Bool} {b : Bool} {x y : Fin n}

theorem sources_part (hc : Closed N f) (hx : f x = b) :
    sources (part N f b) x = sources N x := by
  ext z
  simp only [sources,mem_filter,mem_univ,true_and,mem_part]
  exact ⟨And.left,fun h => ⟨h,(hc z x h).trans hx⟩⟩

theorem masks_part (hc : Closed N f) (M : ℕ) (w : Rows n p) (hx : f x = b) :
    (x ∈ (selected (part N f b) M w).src ↔ x ∈ (selected N M w).src) ∧
    (x ∈ (selected (part N f b) M w).mid ↔ x ∈ (selected N M w).mid) ∧
    (x ∈ (selected (part N f b) M w).dst ↔ x ∈ (selected N M w).dst) := by
  have ho : part N f b x = N x := by rw [part,ite_eq_left hx]
  have test (d : Fin n → ℕ) (k : ℕ) : x ∈ aboveCount d k ↔ k ≤ d x := by
    simp [aboveCount]
  simp [selected,masks,PinDegrees.sites,PinDegrees.mid,test,pinDegrees,ho,sources_part hc hx]

theorem keep_part (hc : Closed N f) (M : ℕ) (w : Rows n p) (hx : f x = b) (hy : f y = b) :
    keep (selected (part N f b) M w) x y = keep (selected N M w) x y := by
  obtain ⟨hs,hm,_⟩ := masks_part hc M w hx
  obtain ⟨_,hn,ht⟩ := masks_part hc M w hy
  rw [Bool.eq_iff_iff,keep_iff,keep_iff,hs,hm,hn,ht]

theorem filtered (hc : Closed N f) (b : Bool) (M : ℕ) (w : Rows n p) :
    reduced (part N f b) M w = part (reduced N M w) f b := by
  funext x
  by_cases hx : f x = b
  · have ho : part N f b x = N x := by rw [part,ite_eq_left hx]
    have ht : part (reduced N M w) f b x = reduced N M w x := by rw [part,ite_eq_left hx]
    rw [ht]
    simp only [reduced,prune,ho]
    exact List.filter_congr fun y hy => keep_part hc M w hx ((hc x y hy).symm.trans hx)
  · simp [reduced,prune,part,hx]

theorem closed_reduced (hc : Closed N f) (M : ℕ) (w : Rows n p) : Closed (reduced N M w) f :=
  fun x y h => hc x y ((mem_prune (selected N M w) N x y).mp h).1

end DyadicRank.MomentIsland
