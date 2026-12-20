import MathProofs.HasseStarForest.CliqueNetworkBijection
import MathProofs.HasseStarForest.StanleyIdentity

/-!
# The residue of the number of linear extensions of the network's oracle poset

The network's items are items of `MathProofs.HasseStarForest.Cut`, so the oracle poset of
`IntervalStarOracleSize.Oracle` and Theorem E of `StanleyIdentity` apply to them.  Under the
prime bound of the record the hypotheses of Theorem E hold for every network: the items point
forward, the sizes are positive, and the sink mass lies in the band `[T, T + p)` — the carries
out of the last injector end at the sink, and `2 W H` exceeds the supply.  So the number of
linear extensions of the oracle poset is, modulo `p`, the unit `(K! ∏ d)⁻¹ u` times
`(-1) ^ (4m + k + 1)` times the number of multicolored cliques.
-/

namespace HasseStarForest.CliqueNetwork

open scoped BigOperators
open PartiteClique HasseStarForest.Cut SignedFilter IntervalStarOracleSize OracleResidue StanleyIdentity

variable {k : ℕ} {G : PartiteGraph k} (net : Network k G)

theorem d_pos (e : net.Item) : 0 < net.d e := by
  have hW := W_pos net
  have hH : 0 < net.H := by have := net.hHm; omega
  have hk := net.hk
  have hS : 0 < net.W * (net.H + 2 * net.m) := Nat.mul_pos hW (by omega)
  have hE : 0 < net.W * 2 := Nat.mul_pos hW (by omega)
  have hC : ∀ a : Fin net.m, 0 < net.W * (net.H + 2 * (net.m - 1 - a.val)) := fun a =>
    Nat.mul_pos hW (by have := a.isLt; omega)
  have hL : 0 < net.W * 1 := Nat.mul_pos hW (by omega)
  have hK : 0 < net.W * (k - 1) := Nat.mul_pos hW (by omega)
  cases e with
  | source =>
      simp only [d_apply, tag_apply, payload_apply, tag_source, payload_source]
      exact Nat.add_pos_right hS (Nat.zero_le _)
  | edge a xy =>
      simp only [d_apply, tag_apply, payload_apply, tag_edge, payload_edge]
      exact Nat.add_pos_right hE (Nat.zero_le _)
  | carry a q =>
      simp only [d_apply, tag_apply, payload_apply, tag_carry, payload_carry]
      exact Nat.add_pos_right (hC a) (Nat.zero_le _)
  | left a x =>
      simp only [d_apply, tag_apply, payload_apply, tag_left, payload_left]
      exact Nat.add_pos_right hL (Nat.zero_le _)
  | right a y =>
      simp only [d_apply, tag_apply, payload_apply, tag_right, payload_right]
      exact Nat.add_pos_right hL (Nat.zero_le _)
  | sel i x =>
      simp only [d_apply, tag_apply, payload_apply, tag_sel, payload_sel]
      exact Nat.add_pos_left hK _

/-- The sink mass is at most the total size. -/
theorem sinkMass_le_sum : sinkMass (net.dst) (net.d) ≤ ∑ e : net.Item, ((net.d e : ℕ) : ℤ) := by
  classical
  unfold sinkMass
  apply Finset.sum_le_sum
  intro e _
  split_ifs <;> simp

/-- The carries out of the last injector end at the sink, so their total size is at most the
sink mass. -/
theorem sinkMass_ge_carries {a : Fin net.m} (ha : a.val + 1 = net.m) :
    ((∑ q : Fin (net.U + 1), net.d (Item.carry a q) : ℕ) : ℤ) ≤ sinkMass (net.dst) (net.d) := by
  classical
  have hnone : ∀ q : Fin (net.U + 1), net.dst (Item.carry a q) = none := by
    intro q
    show CliqueNetwork.dst net.toShape (Item.carry a q) = none
    simp [dst, ha]
  have h1 : ((∑ q : Fin (net.U + 1), net.d (Item.carry a q) : ℕ) : ℤ)
      = ∑ q : Fin (net.U + 1),
          (if net.dst (Item.carry a q) = none then ((net.d (Item.carry a q) : ℕ) : ℤ) else 0) := by
    push_cast
    exact Finset.sum_congr rfl fun q _ => by simp only [hnone q, ite_true]
  rw [h1]
  unfold sinkMass
  calc
    (∑ q : Fin (net.U + 1),
        (if net.dst (Item.carry a q) = none then ((net.d (Item.carry a q) : ℕ) : ℤ) else 0))
        = ∑ e ∈ (Finset.univ : Finset (Fin (net.U + 1))).image (Item.carry a),
            (if net.dst e = none then ((net.d e : ℕ) : ℤ) else 0) :=
      (Finset.sum_image (fun x _ y _ h => carry_injective _ _ h)).symm
    _ ≤ ∑ e ∈ Finset.univ, (if net.dst e = none then ((net.d e : ℕ) : ℤ) else 0) :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem T_le_sinkMass (hU : 1 ≤ net.U) : net.T ≤ sinkMass (net.dst) (net.d) := by
  have hm : 1 ≤ net.m := m_pos net.toShape
  obtain ⟨a, ha⟩ : ∃ a : Fin net.m, a.val + 1 = net.m := ⟨⟨net.m - 1, by omega⟩, by simp; omega⟩
  have hge := sinkMass_ge_carries net ha
  have ha' : a.val = net.m - 1 := by omega
  have hval : (∑ q : Fin (net.U + 1), net.d (Item.carry a q) : ℕ)
      = (net.U + 1) * (net.W * net.H) + ∑ q : Fin (net.U + 1), (q : ℕ) := by
    have h1 : ∀ q : Fin (net.U + 1), net.d (Item.carry a q) = net.W * net.H + (q : ℕ) := by
      intro q
      simp [d_apply, tag_apply, payload_apply, ha']
    rw [Finset.sum_congr rfl (fun q _ => h1 q), Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    ring
  rw [hval] at hge
  have key : net.W * (net.H + 2 * net.m) + net.U
      ≤ (net.U + 1) * (net.W * net.H) + ∑ q : Fin (net.U + 1), (q : ℕ) := by
    have hW := W_pos net
    have hA : net.W * (2 * net.m + 2) < net.W * net.H := Nat.mul_lt_mul_left hW net.hHm
    have hA' : 2 * (net.W * net.m) + 2 * net.W < net.W * net.H := by nlinarith [hA]
    have h2 : 2 * (net.W * net.H) ≤ (net.U + 1) * (net.W * net.H) :=
      Nat.mul_le_mul_right _ (by omega)
    have hT : net.W * (net.H + 2 * net.m) = net.W * net.H + 2 * (net.W * net.m) := by ring
    rw [hT]
    have hUW := U_lt_W net
    have hnn : 0 ≤ ∑ q : Fin (net.U + 1), (q : ℕ) := Finset.sum_nonneg fun _ _ => Nat.zero_le _
    omega
  refine le_trans ?_ hge
  show ((net.W * (net.H + 2 * net.m) + net.U : ℕ) : ℤ) ≤ _
  exact_mod_cast key

theorem sinkMass_lt (hp : net.T + 1 + ∑ e ∈ Finset.univ, ((net.d e : ℕ) : ℤ) < (p : ℤ)) :
    sinkMass (net.dst) (net.d) < net.T + (p : ℤ) := by
  have h1 := sinkMass_le_sum net
  have h2 : ∑ e : net.Item, ((net.d e : ℕ) : ℤ) = ∑ e ∈ Finset.univ, ((net.d e : ℕ) : ℤ) := rfl
  omega

/-- **The one-query residue of the network.**  For a prime `p` above the number of anchors and
above `T + 1 + ∑ d`, the number of linear extensions of the oracle poset of the network's items
is, modulo `p`, the unit `(K! ∏ d)⁻¹ u` times `(-1) ^ (4m + k + 1)` times the number of
multicolored cliques. -/
theorem extensionCount_residue_zmod {p : ℕ} [Fact p.Prime] (hU : 1 ≤ net.U)
    (hKp : 1 + 2 * net.m + k < p)
    (hp : net.T + 1 + ∑ e ∈ Finset.univ, ((net.d e : ℕ) : ℤ) < (p : ℤ)) :
    ∃ u : ℕ,
      (Fintype.card (Oracle p (net.T) (net.dst) (net.d))).factorial = p ^ (1 + 2 * net.m + k) * u ∧
      ((u : ℕ) : ZMod p) ≠ 0 ∧
      ((extensionCount (net.src) (net.dst) (net.d) (net.T) p : ℕ) : ZMod p)
        = (((Nat.factorial (1 + 2 * net.m + k) * (∏ e, net.d e) : ℕ) : ZMod p))⁻¹ * ((u : ℕ) : ZMod p) *
            (((-1 : ℤ) ^ (4 * net.m + k + 1) * (mcliqueCount G : ℤ)) : ZMod p) := by
  obtain ⟨u, hu, hz, hres⟩ :=
    oracleResidue_zmod (net.src) (net.dst) (net.d) (net.T) p (le_of_lt (T_pos net))
      hKp (by omega) hp (d_pos net) (forward net.toShape) (T_le_sinkMass net hU)
      (sinkMass_lt net hp)
  exact ⟨u, hu, hz, by rw [signedCount_eq net] at hres; exact hres⟩

/-- The same, as a reduction of a rational in the sense of `IntervalPrimeFilter.Reduces`. -/
theorem extensionCount_residue {p : ℕ} [Fact p.Prime] (hU : 1 ≤ net.U)
    (hKp : 1 + 2 * net.m + k < p)
    (hp : net.T + 1 + ∑ e ∈ Finset.univ, ((net.d e : ℕ) : ℤ) < (p : ℤ)) :
    ∃ u : ℕ,
      (Fintype.card (Oracle p (net.T) (net.dst) (net.d))).factorial = p ^ (1 + 2 * net.m + k) * u ∧
      ((u : ℕ) : ZMod p) ≠ 0 ∧
      Reduces p (((Nat.factorial (1 + 2 * net.m + k) : ℕ) : ℚ) * (∏ e, ((net.d e : ℕ) : ℚ)) *
          ((extensionCount (net.src) (net.dst) (net.d) (net.T) p : ℕ) : ℚ))
        (((u : ℕ) : ZMod p) *
          (((-1 : ℤ) ^ (4 * net.m + k + 1) * (mcliqueCount G : ℤ)) : ZMod p)) := by
  obtain ⟨u, hu, hz, hred⟩ :=
    oracleResidue (net.src) (net.dst) (net.d) (net.T) p (le_of_lt (T_pos net))
      hKp (by omega) hp (d_pos net) (forward net.toShape) (T_le_sinkMass net hU)
      (sinkMass_lt net hp)
  exact ⟨u, hu, hz, by rw [signedCount_eq net] at hred; exact hred⟩

end HasseStarForest.CliqueNetwork
