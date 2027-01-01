import MathProofs.DyadicRank.StoredBodyFlow

/-! Flattening the doubled grid commutes with loading an active product.
On an unused row every original entry is zero. Only its copy at the
anchor has value one. Neither kind of copy carries a tangent. -/
noncomputable section
namespace DyadicRank.StoredBody
open StoredBit StoredLift
variable {n p q i x : ℕ} (a : Fin n) (u : List ℕ) (v d : Weight q)

theorem split_index (i : ℕ) (hx : x < 2*n) :
    index n i x / (2*n) = i ∧ index n i x % (2*n) = x := by
  unfold index
  refine ⟨?_,Nat.mul_add_mod_of_lt hx⟩
  rw [Nat.mul_comm, Nat.mul_add_div (show 0 < 2*n by omega), Nat.div_eq_of_lt hx, Nat.add_zero]

theorem load_at (hi : i < p+2) (hx : x < 2*n) :
    loadRow p a u v d (loc n i x) =
      (assign n a.val u v (index n i x), changeBy v d (StoredLift.factors n u (index n i x))) := by
  unfold loadRow signal
  rw [show loc n i x = address (index n i x) from rfl]
  rw [tangent_at n u v d (index_lt hi hx),
    show (address (index n i x)-1)/2 = index n i x by unfold address; omega]

def bundle (s : List Site) : PairMod q := (product v s,changeBy v d s)

theorem load_original (hi : i < p+2) (ha : i < opened u + 2) (z : Fin n) :
    loadRow p a u v d (loc n i z.val) =
      bundle v d ((members u i).map fun k => (k,z.val)) := by
  have hz : z.val < 2*n := by omega
  obtain ⟨hr,hc⟩ := split_index i hz
  rw [load_at a u v d hi hz]
  simp only [assign,StoredLift.factors,hr,hc,ha,z.isLt,ite_true,bundle]

theorem load_copy (hi : i < p+2) :
    loadRow p a u v d (loc n i (n+a.val)) =
      castJet q (if i < opened u + 2 then StoredWalk.Jet.zero else StoredWalk.Jet.one) := by
  have hz : n+a.val < 2*n := by omega
  obtain ⟨hr,hc⟩ := split_index i hz
  rw [load_at a u v d hi hz]
  by_cases h : i < opened u + 2 <;>
    simp [assign,StoredLift.factors,hr,hc,h,changeBy,castJet,StoredWalk.Jet.zero,StoredWalk.Jet.one]

theorem load_unused (hi : i < p+2) (ha : opened u + 2 ≤ i) (z : Fin n) :
    loadRow p a u v d (loc n i z.val) = castJet q StoredWalk.Jet.zero := by
  have hz : z.val < 2*n := by omega
  obtain ⟨hr,hc⟩ := split_index i hz
  have hf : StoredLift.factors n u (index n i z.val) = [] := unused (by rw [hr]; exact ha)
  rw [load_at a u v d hi hz, hf]
  simp [assign,hr,hc,Nat.not_lt.mpr ha,show z.val ≠ n+a.val by omega,changeBy,
    castJet,StoredWalk.Jet.zero]

end DyadicRank.StoredBody
