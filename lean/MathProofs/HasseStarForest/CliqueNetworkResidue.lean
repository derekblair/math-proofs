import MathProofs.HasseStarForest.CliqueNetworkBijection
import MathProofs.HasseStarForest.StanleyIdentity

/-!
# The residue of the number of linear extensions of the network's oracle poset

The network's items are items of `MathProofs.HasseStarForest.Cut`, so the oracle poset of
`IntervalStarOracleSize.Oracle` and Theorem E of `StanleyIdentity` apply to them.  Under the
prime bound of the record the hypotheses of Theorem E hold for every network: the items point
forward, the sizes are positive, and the sink mass lies in the band `[T, T + p)` — the carries
out of the last injector end at the sink, and `W · H` exceeds `W · H + 2 W m + U - U · W H`.
So the number of linear extensions of the oracle poset is, modulo `p`, the unit
`(K! ∏ d)⁻¹ u` times `(-1) ^ (4m + k + 1)` times the number of multicolored cliques.
-/

namespace HasseStarForest.CliqueNetwork

open scoped BigOperators
open PartiteClique HasseStarForest.Cut SignedFilter IntervalStarOracleSize OracleResidue StanleyIdentity

variable {k : ℕ} {G : PartiteGraph k} (net : Network k G)

/-- Every item has positive size: the tag is positive and the payload is nonnegative. -/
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
      simp only [Network.d_apply, tag_source, payload_source]
      omega
  | edge a xy =>
      simp only [Network.d_apply, tag_edge]
      omega
  | carry a q =>
      simp only [Network.d_apply, tag_carry, payload_carry]
      have hca := hC a
      omega
  | left a x =>
      simp only [Network.d_apply, tag_left, payload_left]
      omega
  | right a y =>
      simp only [Network.d_apply, tag_right, payload_right]
      omega
  | sel i x =>
      simp only [Network.d_apply, tag_sel, payload_sel]
      omega

/-- The sink mass is at most the total size. -/
theorem sinkMass_le_sum : sinkMass (net.dst) (net.d) ≤ ∑ e : net.Item, ((net.d e : ℕ) : ℤ) := by
  classical
  unfold sinkMass
  apply Finset.sum_le_sum
  intro e _
  by_cases h : net.dst e = none
  · simp [h]
  · simp only [h, Network.d_apply]
    push_cast
    positivity

/-- The carries out of the last injector end at the sink, so their total size is at most the
sink mass. -/
theorem sinkMass_ge_carries {a : Fin net.m} (ha : a.val + 1 = net.m) :
    ((∑ q : Fin (net.U + 1), net.d (Item.carry a q) : ℕ) : ℤ) ≤ sinkMass (net.dst) (net.d) := by
  classical
  have hnone : ∀ q : Fin (net.U + 1), net.dst (Item.carry a q) = none := by
    intro q
    show CliqueNetwork.dst net.sh (Item.carry a q) = none
    simp [dst, ha]
  have hinj : ∀ x ∈ (Finset.univ : Finset (Fin (net.U + 1))), ∀ y ∈ Finset.univ,
      Item.carry (sh := net.sh) a x = Item.carry (sh := net.sh) a y → x = y :=
    fun x _ y _ h => carry_injective net.sh a h
  have himg := Finset.sum_image
    (f := fun e : net.Item => if net.dst e = none then ((net.d e : ℕ) : ℤ) else 0) hinj
  have h1 : ((∑ q : Fin (net.U + 1), net.d (Item.carry a q) : ℕ) : ℤ)
      = ∑ q ∈ (Finset.univ : Finset (Fin (net.U + 1))),
          (if net.dst (Item.carry (sh := net.sh) a q) = none
            then ((net.d (Item.carry (sh := net.sh) a q) : ℕ) : ℤ) else 0) := by
    push_cast
    exact Finset.sum_congr rfl fun q _ => by simp only [hnone q, ite_true]
  rw [h1, ← himg]
  unfold sinkMass
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
  intro e _ _
  split_ifs
  · positivity
  · simp

/-- The sink mass carries at least the supply `T`: the last injector's carries alone weigh
`(U + 1) W H + U (U + 1) / 2`, which exceeds `W H + 2 W m + U`. -/
theorem T_le_sinkMass (hU : 1 ≤ net.U) : net.T ≤ sinkMass (net.dst) (net.d) := by
  have hm : 1 ≤ net.m := m_pos net.sh
  obtain ⟨a, ha⟩ : ∃ a : Fin net.m, a.val + 1 = net.m := ⟨⟨net.m - 1, by omega⟩, by simp; omega⟩
  have hge := sinkMass_ge_carries net ha
  have ha' : a.val = net.m - 1 := by omega
  have hval : (∑ q : Fin (net.U + 1), net.d (Item.carry a q) : ℕ)
      = (net.U + 1) * (net.W * net.H) + ∑ q : Fin (net.U + 1), (q : ℕ) := by
    have h1 : ∀ q : Fin (net.U + 1), net.d (Item.carry a q) = net.W * net.H + (q : ℕ) := by
      intro q
      simp [Network.d_apply, tag_carry, payload_carry, ha']
    rw [Finset.sum_congr rfl (fun q _ => h1 q), Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    rfl
  rw [hval] at hge
  have key : net.W * (net.H + 2 * net.m) + net.U
      ≤ (net.U + 1) * (net.W * net.H) + ∑ q : Fin (net.U + 1), (q : ℕ) := by
    have hW := W_pos net
    have hA : net.W * (2 * net.m + 2) < net.W * net.H := Nat.mul_lt_mul_of_pos_left net.hHm hW
    have hA' : 2 * (net.W * net.m) + 2 * net.W < net.W * net.H := by nlinarith [hA]
    have hWH0 : 0 ≤ net.W * net.H := Nat.zero_le _
    have h2 : 2 * (net.W * net.H) ≤ (net.U + 1) * (net.W * net.H) := by nlinarith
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
  have hT : 0 ≤ net.T := le_of_lt (T_pos net)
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
            ((((-1 : ℤ) ^ (4 * net.m + k + 1) * (mcliqueCount G : ℤ) : ℤ) : ZMod p)) := by
  obtain ⟨u, hu, hz, hres⟩ :=
    oracleResidue_zmod (net.src) (net.dst) (net.d) (net.T) p (le_of_lt (T_pos net))
      hKp (by omega) hp (d_pos net) (forward net.sh) (T_le_sinkMass net hU)
      (sinkMass_lt net hp)
  refine ⟨u, hu, hz, ?_⟩
  rw [signedCount_eq net] at hres
  exact hres

/-- The same, as a reduction of a rational in the sense of `IntervalPrimeFilter.Reduces`. -/
theorem extensionCount_residue {p : ℕ} [Fact p.Prime] (hU : 1 ≤ net.U)
    (hKp : 1 + 2 * net.m + k < p)
    (hp : net.T + 1 + ∑ e ∈ Finset.univ, ((net.d e : ℕ) : ℤ) < (p : ℤ)) :
    ∃ u : ℕ,
      (Fintype.card (Oracle p (net.T) (net.dst) (net.d))).factorial = p ^ (1 + 2 * net.m + k) * u ∧
      ((u : ℕ) : ZMod p) ≠ 0 ∧
      IntervalPrimeFilter.Reduces p
          (((Nat.factorial (1 + 2 * net.m + k) : ℕ) : ℚ) * (∏ e, ((net.d e : ℕ) : ℚ)) *
            ((extensionCount (net.src) (net.dst) (net.d) (net.T) p : ℕ) : ℚ))
        (((u : ℕ) : ZMod p) *
          ((((-1 : ℤ) ^ (4 * net.m + k + 1) * (mcliqueCount G : ℤ) : ℤ) : ZMod p))) := by
  obtain ⟨u, hu, hz, hred⟩ :=
    oracleResidue (net.src) (net.dst) (net.d) (net.T) p (le_of_lt (T_pos net))
      hKp (by omega) hp (d_pos net) (forward net.sh) (T_le_sinkMass net hU)
      (sinkMass_lt net hp)
  refine ⟨u, hu, hz, ?_⟩
  rw [signedCount_eq net] at hred
  simpa only [sizeProduct] using hred

end HasseStarForest.CliqueNetwork
