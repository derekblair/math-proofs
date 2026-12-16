import MathProofs.StrongCliqueBound.KGLow.CliquePaddedWoodall

/-!
  #11 `KGLow.LargeT_CPW`: **Wall 1 (Part B, Prop. 4.1)** — Large-`T` bound with exact
  stability slack `T * (Δ - (4k - 2))` for `k - 1 ≤ T ≤ 2k - 1` and `Δ ≥ 4k - 2`
  under `WoodallThm4Prop k` (`PROOF_R1.md` §4).
-/

namespace KGLow

open SimpleGraph KGen

section

private lemma largeT_cpw_arith (k Δ T : ℕ) (hk : 3 ≤ k) (hΔ : 4 * k - 2 ≤ Δ)
    (hT1 : k - 1 ≤ T) (hT2 : T ≤ 2 * k - 1) :
    (2 * k - 1 - T) * Δ + hCPW k T + T * (Δ - (4 * k - 2)) ≤ (2 * k - 1) * (Δ - k + 1) := by
  have h1 := hCPW_superadd hk (a := T) (b := 0) (by omega)
  have hnot : ¬ T ≤ k - 2 := by omega
  have hsubT : ((2 * k - 1 - T : ℕ) : ℤ) = 2 * (k : ℤ) - 1 - T := by omega
  have hsubΔ1 : ((Δ - (4 * k - 2) : ℕ) : ℤ) = (Δ : ℤ) - (4 * k - 2) := by omega
  have hsubΔ2 : ((Δ - k + 1 : ℕ) : ℤ) = (Δ : ℤ) - k + 1 := by omega
  have hsub2k : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
  rw [← Int.ofNat_le]
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    hsubT, hsubΔ1, hsubΔ2, hsub2k]
  have h6le : 6 * k ≤ 4 * k * k := Nat.mul_le_mul_right k (by omega : 6 ≤ 4 * k)
  have h2le : 2 * k ≤ 4 * k * k := Nat.mul_le_mul_right k (by omega : 2 ≤ 4 * k)
  have h4kk : ((4 * k * k : ℕ) : ℤ) = 4 * ((k : ℤ) * k) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Int.mul_assoc]
  by_cases hA : T ≤ 2 * k - 2
  · have hT0 : T = k - 1 ∨ k ≤ T := by omega
    have hs : 2 * k - 2 - T ≤ k - 1 := by omega
    have hs_le : (2 * k - 2 - T) * (2 * (2 * k - 2 - T) + 1) ≤ 4 * k * k - 6 * k + 2 := by
      have h21 : 2 * (2 * k - 2 - T) + 1 ≤ 2 * k - 1 := by omega
      have hm1 : (2 * k - 2 - T) * (2 * (2 * k - 2 - T) + 1) ≤ (k - 1) * (2 * k - 1) :=
        Nat.mul_le_mul hs h21
      have hk2Z : ((4 * k * k - 6 * k + 2 : ℕ) : ℤ) = 4 * ((k : ℤ) * k) - 6 * k + 2 := by
        rw [Nat.cast_add, Nat.cast_sub h6le, h4kk, Nat.cast_mul]; simp only [Nat.cast_ofNat]
      have hid0 : ((4 * k * k - 6 * k + 2 : ℕ) : ℤ) - (((k - 1) * (2 * k - 1) : ℕ) : ℤ) =
          2 * ((k : ℤ) * k) - 3 * k + 1 := by
        rw [hk2Z, Nat.cast_mul]; have : ((k - 1 : ℕ) : ℤ) = k - 1 := by omega
        rw [this, hsub2k]; grind
      have hkk : 3 * k ≤ 2 * (k * k) := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right k (by omega : 3 ≤ 2 * k)
      rw [← Int.ofNat_le] at *; omega
    have hcpw_eq : (hCPW k T : ℤ) =
        4 * ((k : ℤ) * k) - 6 * k + 2 - (2 * k - 2 - T) * (2 * (2 * k - 2 - T) + 1) := by
      rcases hT0 with rfl | hTk
      · unfold hCPW; rw [ite_eq_left le_rfl]
        have hs1 : ((k - 1 : ℕ) : ℤ) = k - 1 := by omega
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, hs1, Nat.cast_ofNat, Nat.cast_one]
        grind
      · unfold hCPW; rw [ite_eq_right (by omega), ite_eq_left hA, Nat.cast_sub hs_le]
        rw [Nat.cast_add, Nat.cast_sub h6le, h4kk, Nat.cast_mul, Nat.cast_mul, Nat.cast_add,
          Nat.cast_mul, Nat.cast_one]
        have hst : ((2 * k - 2 - T : ℕ) : ℤ) = 2 * k - 2 - T := by omega
        rw [hst]; simp only [Nat.cast_ofNat]
    rw [hcpw_eq]
    have hid : (2 * (k : ℤ) - 1) * ((Δ : ℤ) - k + 1) -
        ((2 * k - 1 - T) * Δ + (4 * (k * k) - 6 * k + 2 - (2 * k - 2 - T) * (2 * (2 * k - 2 - T) + 1)) +
          T * (Δ - (4 * k - 2))) =
        (2 * (T : ℤ) - (2 * k - 3)) * ((T : ℤ) - (k - 1)) := by grind
    have hnn := Int.mul_nonneg (by omega : 0 ≤ 2 * (T : ℤ) - (2 * k - 3)) (by omega : 0 ≤ (T : ℤ) - (k - 1))
    omega
  · have hTeq : T = 2 * k - 1 := by omega
    subst hTeq
    have hcpw_eq : (hCPW k (2 * k - 1) : ℤ) = 4 * ((k : ℤ) * k) - 2 * k := by
      unfold hCPW; rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.cast_sub h2le, h4kk, Nat.cast_mul]
      simp only [Nat.cast_ofNat]
    rw [hcpw_eq]
    have hid : (2 * (k : ℤ) - 1) * ((Δ : ℤ) - k + 1) -
        ((2 * k - 1 - ((2 * k - 1 : ℕ) : ℤ)) * Δ + (4 * (k * k) - 2 * k) +
          ((2 * k - 1 : ℕ) : ℤ) * (Δ - (4 * k - 2))) =
        (2 * (k : ℤ) - 1) * ((k : ℤ) - 1) := by rw [hsub2k]; grind
    have hnn := Int.mul_nonneg (by omega : 0 ≤ 2 * (k : ℤ) - 1) (by omega : 0 ≤ (k : ℤ) - 1)
    omega

/-- **Proposition 4.1 (`Wall 1`, Part B):** For `k ≥ 3`, `Δ ≥ 4k - 2`, and Tutte-Berge
witness `U` with `k - 1 ≤ T ≤ 2k - 1 - |U|`, under `WoodallThm4Prop k`:
`|C| + |E(G[U])| + (2k - 1 - T - |U|)Δ + T(Δ - (4k - 2)) ≤ (2k - 1)(Δ - k + 1)`. -/
theorem largeT_cpw_bound_slack {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : 4 * k - 2 ≤ Δ) (hC2k : KGen.IsC2kFree G k)
    (hW : WoodallThm4Prop k)
    (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)
    (hUT : U.card + KGen.compHalfSum (KGen.edgeInducedGraph G C hC) U ≤ 2 * k - 1)
    (hT : k - 1 ≤ KGen.compHalfSum (KGen.edgeInducedGraph G C hC) U) :
    C.card + (KGen.inducedEdges G U).card +
      (2 * k - 1 - KGen.compHalfSum (KGen.edgeInducedGraph G C hC) U - U.card) * Δ +
      KGen.compHalfSum (KGen.edgeInducedGraph G C hC) U * (Δ - (4 * k - 2)) ≤
      (2 * k - 1) * (Δ - k + 1) := by
  let T := KGen.compHalfSum (KGen.edgeInducedGraph G C hC) U
  have h1 := card_edgeFinset_add_inducedEdges_le_delGraph G C hC U Δ hdeg
  have h2 := card_delGraph_edges_le_hCPW G hk hC2k hW C hC U (by omega)
  have harith := largeT_cpw_arith k Δ T hk hΔ hT (by omega)
  have hsum_Δ : U.card * Δ + (2 * k - 1 - T - U.card) * Δ = (2 * k - 1 - T) * Δ := by
    rw [← Nat.add_mul, show U.card + (2 * k - 1 - T - U.card) = 2 * k - 1 - T by omega]
  rw [← hsum_Δ] at harith
  dsimp only [T] at h1 h2 harith
  omega

/-- **Corollary (Wall 1 for Theorem R1):** `|C| ≤ (2k - 1)(Δ - k + 1)` when `k - 1 ≤ T`. -/
theorem largeT_cpw_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : 4 * k - 2 ≤ Δ) (hC2k : KGen.IsC2kFree G k)
    (hW : WoodallThm4Prop k)
    (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)
    (hUT : U.card + KGen.compHalfSum (KGen.edgeInducedGraph G C hC) U ≤ 2 * k - 1)
    (hT : k - 1 ≤ KGen.compHalfSum (KGen.edgeInducedGraph G C hC) U) :
    C.card ≤ (2 * k - 1) * (Δ - k + 1) :=
  le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _)
    (le_trans (Nat.le_add_right _ _) (largeT_cpw_bound_slack G hk hΔ hC2k hW C hC U hdeg hUT hT)))

end
end KGLow
