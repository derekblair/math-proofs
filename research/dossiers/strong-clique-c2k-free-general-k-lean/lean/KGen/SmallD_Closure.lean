module

public import KGen.SmallD_Realize
public import KGen.HamAvg
public import KGen.UnifiedAccounting

/-!
  #23 `KGen.SmallD_Closure`: Lifting Hamilton permutations on `U'` to `C_{2k}` in `G`,
  handling the `u' = 2k - 1` non-edge case and the `HamAvg` sparse-induced case.
-/

namespace KGen

open SimpleGraph

@[expose] public section

/-- Any Hamilton permutation on `U'` with weight `≥ 2 * k` contradicts `C_{2k}`-freeness. -/
theorem absurd_of_hamWt_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {C : Finset (Sym2 V)} {k : ℕ}
    (hk : 3 ≤ k) (hC2k : IsC2kFree G k) (hC : CCKP43M.IsStrongCliqueSet G C)
    {U U' : Finset V} (hU' : U' ⊆ U)
    (hdeg_ext : ∀ x ∈ U', 2 * k - 1 ≤ (extNbrs C U x).card)
    (hn : 3 ≤ U'.card) (e : Fin U'.card ≃ U')
    (π₀ : Equiv.Perm (Fin U'.card))
    (hwt : 2 * k ≤ hamWt (by omega) (edgeWeight G (fun i => (e i).1)) π₀) :
    False := by
  let f : Fin U'.card → V := fun i => (e i).1
  have hf_mem : ∀ a, f a ∈ U' := fun a => (e a).2
  have hf_inj : Function.Injective f := Subtype.val_injective.comp e.injective
  have hcommon : ∀ a b : Fin U'.card, a ≠ b → ¬ G.Adj (f a) (f b) →
      k ≤ ((G.neighborFinset (f a) ∩ G.neighborFinset (f b)) \ U).card := fun a b hne hnadj => by
    refine common_neighbors_ge_of_nonadj hk hC2k hC (hU' (hf_mem a)) (hU' (hf_mem b))
      (fun heq => hne (hf_inj heq)) hnadj ?_ ?_ ?_ ?_ (hdeg_ext _ (hf_mem a)) (hdeg_ext _ (hf_mem b))
    · rw [Finset.disjoint_left]; intro z hz; exact (Finset.mem_filter.mp hz).2.1
    · rw [Finset.disjoint_left]; intro z hz; exact (Finset.mem_filter.mp hz).2.1
    · intro z hz; exact (Finset.mem_filter.mp hz).2.2
    · intro z hz; exact (Finset.mem_filter.mp hz).2.2
  obtain ⟨L, c, _, hcyc⟩ := even_weight_cycle_interpolation hn hk (edgeWeight G f)
    (edgeWeight_symm G f) (fun a b _ => edgeWeight_pos G f a b) (edgeWeight_le_two G f) ⟨π₀, hwt⟩
  obtain ⟨u, p, hp, hlen⟩ :=
    c2k_of_simpleCycle_2k G hU' hk (by omega) f hf_mem hf_inj hcommon c hcyc
  exact hC2k ⟨u, p, hp, hlen⟩

/-- If `U'.card = 2 * k - 1` and `G[U']` contains a non-edge, `C_{2k}` exists (contradiction). -/
theorem absurd_of_U'_eq_two_k_sub_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {C : Finset (Sym2 V)} {k : ℕ}
    (hk : 3 ≤ k) (hC2k : IsC2kFree G k) (hC : CCKP43M.IsStrongCliqueSet G C)
    {U U' : Finset V} (hU' : U' ⊆ U)
    (hdeg_ext : ∀ x ∈ U', 2 * k - 1 ≤ (extNbrs C U x).card)
    (hcard : U'.card = 2 * k - 1)
    {x y : V} (hx : x ∈ U') (hy : y ∈ U') (hxy_ne : x ≠ y) (hxy_nadj : ¬ G.Adj x y) :
    False := by
  classical
  obtain ⟨e0⟩ := Fintype.truncEquivFin U'
  have hcard_fin : Fintype.card U' = U'.card := Fintype.card_coe U'
  let e : Fin U'.card ≃ U' := (Fin.castOrderIso hcard_fin.symm).toEquiv.trans e0.symm
  have hn : 3 ≤ U'.card := by omega
  let f0 : Fin U'.card := ⟨0, by omega⟩
  let f1 : Fin U'.card := ⟨1, by omega⟩
  have h01 : f0 ≠ f1 := fun h => by have := congrArg Fin.val h; simp [f0, f1] at this
  let a := e.symm ⟨x, hx⟩
  let b := e.symm ⟨y, hy⟩
  have hab : a ≠ b := fun h => hxy_ne (congrArg Subtype.val (e.symm.injective h))
  let π₁ := Equiv.swap f0 a
  let π₀ := π₁.trans (Equiv.swap (π₁ f1) b)
  have hπ0 : π₀ f0 = a := by
    dsimp [π₀, π₁]
    have hπ1_f0 : Equiv.swap f0 a f0 = a := Equiv.swap_apply_left f0 a
    have hπ1_f1_ne : Equiv.swap f0 a f1 ≠ a := by
      intro h
      exact h01 ((Equiv.swap f0 a).injective (hπ1_f0.trans h.symm))
    rw [hπ1_f0, Equiv.swap_apply_of_ne_of_ne hπ1_f1_ne.symm hab]
  have hπ1 : π₀ f1 = b := by
    dsimp [π₀]
    exact Equiv.swap_apply_left (π₁ f1) b
  have hsucc0 : succMod U'.card (by omega) f0 = f1 := by
    apply Fin.ext
    dsimp [succMod, f0, f1]
    exact Nat.mod_eq_of_lt (by omega)
  have hwt : 2 * k ≤ hamWt (by omega) (edgeWeight G (fun i => (e i).1)) π₀ := by
    dsimp [hamWt]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ f0)]
    have hterm0 :
        edgeWeight G (fun i => (e i).1) (π₀ f0) (π₀ (succMod U'.card (by omega) f0)) = 2 := by
      rw [hsucc0, hπ0, hπ1]
      dsimp [edgeWeight, a, b]
      rw [if_neg]
      rw [e.apply_symm_apply, e.apply_symm_apply]
      exact hxy_nadj
    have hrest : (Finset.univ.erase f0).card ≤
        ∑ i ∈ Finset.univ.erase f0,
          edgeWeight G (fun i => (e i).1) (π₀ i) (π₀ (succMod U'.card (by omega) i)) := by
      calc (Finset.univ.erase f0).card = ∑ _i ∈ Finset.univ.erase f0, 1 := by simp
        _ ≤ ∑ i ∈ Finset.univ.erase f0,
              edgeWeight G (fun i => (e i).1) (π₀ i) (π₀ (succMod U'.card (by omega) i)) :=
          Finset.sum_le_sum fun i _ => edgeWeight_pos G _ _ _
    have hcard_erase : (Finset.univ.erase f0).card = 2 * k - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ f0), Finset.card_fin, hcard]
      omega
    omega
  exact absurd_of_hamWt_ge G hk hC2k hC hU' hdeg_ext hn e π₀ hwt

/-- Sparse-induced `HamAvg` refutation: if `k + 1 ≤ U'.card` and
    `(inducedEdges G U').card ≤ (U'.card - k) * (U'.card - 1)`, then `False`. -/
theorem absurd_of_sparse_induced {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {C : Finset (Sym2 V)} {k : ℕ}
    (hk : 3 ≤ k) (hC2k : IsC2kFree G k) (hC : CCKP43M.IsStrongCliqueSet G C)
    {U U' : Finset V} (hU' : U' ⊆ U)
    (hdeg_ext : ∀ x ∈ U', 2 * k - 1 ≤ (extNbrs C U x).card)
    (hk1 : k + 1 ≤ U'.card)
    (hsparse : (inducedEdges G U').card ≤ (U'.card - k) * (U'.card - 1)) :
    False := by
  classical
  obtain ⟨e0⟩ := Fintype.truncEquivFin U'
  have hcard_fin : Fintype.card U' = U'.card := Fintype.card_coe U'
  let e : Fin U'.card ≃ U' := (Fin.castOrderIso hcard_fin.symm).toEquiv.trans e0.symm
  let f : Fin U'.card → V := fun i => (e i).1
  have hf_inj : Function.Injective f := Subtype.val_injective.comp e.injective
  let H : SimpleGraph (Fin U'.card) := G.comap f
  have hH_card : H.edgeFinset.card ≤ (inducedEdges G U').card := by
    have hsub : H.edgeFinset.image (Sym2.map f) ⊆ inducedEdges G U' := by
      intro x hx
      obtain ⟨eH, heH, rfl⟩ := Finset.mem_image.mp hx
      rcases eH with ⟨a, b⟩
      have hadj : G.Adj (f a) (f b) := (H.mem_edgeFinset).mp heH
      refine Finset.mem_filter.mpr ⟨(G.mem_edgeFinset).mpr hadj, fun v hv => ?_⟩
      simp only [Sym2.map_mk, Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact (e a).2
      · exact (e b).2
    have hinj : Set.InjOn (Sym2.map f) H.edgeFinset := by
      rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hxy
      rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at hxy
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hf_inj h1, hf_inj h2]
      · rw [hf_inj h1, hf_inj h2]
        exact Quot.sound (Sym2.Rel.swap b₂ a₂)
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  have hsum_adj := sum_erase_weight_adj1 H
  have hsum_eq : ∑ a : Fin U'.card, ∑ b ∈ Finset.univ.erase a, edgeWeight G f a b =
      2 * (U'.card * (U'.card - 1)) - 2 * H.edgeFinset.card := by
    rw [← hsum_adj]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb => ?_
    have hne : a ≠ b := (Finset.mem_erase.mp hb).1.symm
    simp [hne, edgeWeight, H]
  have hmul_le : 2 * H.edgeFinset.card ≤ 2 * ((U'.card - k) * (U'.card - 1)) := by omega
  have hmul_id : 2 * (U'.card * (U'.card - 1)) - 2 * ((U'.card - k) * (U'.card - 1)) =
      (U'.card - 1) * (2 * k) := by
    have h1 : U'.card * (U'.card - 1) - (U'.card - k) * (U'.card - 1) = k * (U'.card - 1) := by
      rw [← Nat.sub_mul]
      congr 1
      omega
    calc 2 * (U'.card * (U'.card - 1)) - 2 * ((U'.card - k) * (U'.card - 1))
        = 2 * (U'.card * (U'.card - 1) - (U'.card - k) * (U'.card - 1)) := (Nat.mul_sub 2 _ _).symm
      _ = 2 * (k * (U'.card - 1)) := by rw [h1]
      _ = (U'.card - 1) * (2 * k) := by rw [Nat.mul_comm k (U'.card - 1), ← Nat.mul_assoc,
          Nat.mul_comm 2 (U'.card - 1), Nat.mul_assoc]
  have hge : (U'.card - 1) * (2 * k) ≤
      ∑ a : Fin U'.card, ∑ b ∈ Finset.univ.erase a, edgeWeight G f a b := by
    rw [hsum_eq]; omega
  obtain ⟨π₀, hwt⟩ := exists_hamWt_ge_of_sum_ge (n := U'.card) (by omega) (by omega)
    (edgeWeight G f) (2 * k) hge
  exact absurd_of_hamWt_ge G hk hC2k hC hU' hdeg_ext (by omega) e π₀ hwt

end

end KGen
