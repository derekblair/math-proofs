import MathProofs.DyadicRank.StoredJetPins
import MathProofs.DyadicRank.MomentScaleLeaf
import MathProofs.DyadicRank.SieveBudget
import MathProofs.DyadicRank.Assembly

/-! Price the very stores used in the dual evaluation. There is no
field instance on the dual ring. A surviving middle row always gives
a one-internal-role path, regardless of the merges that produced it. -/
noncomputable section
namespace DyadicRank.StoredJet
open Hier
open MomentGrid (w)
variable {n r p : ℕ} {K : Type} [CommRing K]

def paths (zs : List (Fin n → K)) := zs.map fun z => [z]

theorem paths_le (o : Order (Fin n)) (a : Store (Fin n) K (depth o))
    (h : Fits r (depth o) a) (zs : List (Fin n → K)) :
    ((paths zs).map (chainCost o a)).sum ≤
      zs.length*n*pathRate (depth o) r (width (depth o) r 1) := by
  induction zs with
  | nil => simp [paths]
  | cons z zs ih =>
    have ht := chainCost_le o a [z] r (width (depth o) r 1) h le_rfl
    rw [Arena.length_eq,List.length_singleton,one_mul] at ht
    rw [show paths (z::zs) = [z] :: paths zs from rfl,List.map_cons,List.sum_cons,List.length_cons]
    exact (Nat.add_le_add ht ih).trans_eq (by ring)

def leafCost (o : Order (Fin n)) (a : Store (Fin n) K (depth o))
    (R : ℕ) (zs : List (Fin n → K)) : ℝ :=
  (((paths zs).map (chainCost o a)).sum : ℕ) +
    traversal R w (paths zs) (depth o) o.vertices (stored o a)

def cap (n d r p : ℕ) : ℝ :=
  let R := width d r 1
  ((p*n*pathRate d r R : ℕ) : ℝ) + n*traversalRate d p R w

theorem leafCost_le (o : Order (Fin n)) (a : Store (Fin n) K (depth o))
    (hr : 1 ≤ r) (h : Fits r (depth o) a) (zs : List (Fin n → K)) (hz : zs.length ≤ p) :
    leafCost o a (width (depth o) r 1) zs ≤ cap n (depth o) r p := by
  have hR : 1 ≤ width (depth o) r 1 := hr.trans (Nat.le_add_right _ _)
  have hw : 2 ≤ w := by norm_num [w]
  have hf : ∀ ws ∈ paths zs, Fits (width (depth o) r 1) (depth o) (stored o a ws) := by
    intro ws hm
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hm
    exact flip_fits (chain_fits o a [z] r h)
  have ht := traversal_le _ w (paths zs) (depth o) o.vertices (stored o a) hR hw (Nat.le_pow_clog (by decide) _) hf
  rw [Arena.length_eq,show (paths zs).length = zs.length by simp [paths]] at ht
  exact add_le_add (Nat.cast_le.mpr ((paths_le o a h zs).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hz))))
    (ht.trans (mul_le_mul_of_nonneg_left (Sieve.rate_mono _ _ w hw hR hz) (by positivity)))

end DyadicRank.StoredJet
