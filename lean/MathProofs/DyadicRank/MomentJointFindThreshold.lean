import MathProofs.DyadicRank.MomentJointFindRows
import MathProofs.DyadicRank.MomentDensityParts
import MathProofs.DyadicRank.MomentJointStair

/-! Conditions for finding the proposed split without passing a
vertex or a colouring. Equality at a threshold stays on side zero. -/
noncomputable section
namespace DyadicRank.MomentJoint
open MomentDensity (Eligible Parts)
open MomentTwin (Undirected)
open Route (Input)
open Sieve.Pinned (Rows)
variable {n d r : ℕ} {N : Input n} {u : Fin n} {f : Fin n → Bool} {o : Order (Fin n)}

def Above (N : Input n) (d : ℕ) (f : Fin n → Bool) :=
  ∀ x, f x = true →
    3*d*MomentDensity.arcs N (MomentLink.name N x) < MomentDensity.tickets N (MomentLink.name N x)

theorem exact_colour (hf : Eligible (puncture N u) d f) (ha : Above (puncture N u) d f) :
    colour N u d = f := by
  funext x
  exact Bool.eq_iff_iff.mpr ⟨MomentDensity.contains hf x,
    fun h => (MomentDensity.side_iff _ _ _).mpr (ha x h)⟩

theorem recovered (hn : ∀ x, x ∉ N x) (hu : Universal N u)
    (he : ∀ x, Universal N x → x = u)
    (hf : Eligible (puncture N u) d f) (ha : Above (puncture N u) d f) :
    propose N d = some (u,f) := by
  rw [propose,unique_hub hn hu he,Option.map_some,exact_colour hf ha]

theorem multipartite (hn : ∀ x, x ∉ N x) (hs : Undirected N) (hu : Universal N u)
    (he : ∀ x, Universal N x → x = u) (hc : Closed N u f)
    (hp : Parts (puncture N u) f d) (ha : Above (puncture N u) d f) :
    propose N d = some (u,f) ∧ Light (part N u f false) u (d+1) := by
  have ht := puncture_closed.mpr hc
  have hl : ∀ x, x ∉ puncture N u x :=
    fun x h => hn x ((mem_puncture _ _ _ _).mp h).1
  exact ⟨recovered hn hu he (MomentDensity.multipartite hl (symmetric hs u) ht hp) ha,
    light_after hu hs hc (MomentDensity.part_rows ht hp)⟩

theorem detected (hn : ∀ x, x ∉ N x) (hs : Undirected N) (hu : Universal N u)
    (he : ∀ x, Universal N x → x = u) (hc : Closed N u f)
    (hp : Parts (puncture N u) f 2) (ha : Above (puncture N u) 2 f)
    (hb : bounded (Sparse.host (part N u f true)) 2 (depth o) o.vertices)
    (hr : 2^20 ≤ r) (hz : n ≤ 32*r^4) (hl : n*(7*r^3) ≤ Arena.entries N)
    (M : ℕ) (w : Rows n 3) :
    propose N 2 = some (u,f) ∧ units o N u f M w ≤ 15*(Arena.entries N*r) := by
  obtain ⟨hq,ht⟩ := multipartite hn hs hu he hc hp ha
  exact ⟨hq,stair hc hs hn ht hb hr hz hl M w⟩

end DyadicRank.MomentJoint
