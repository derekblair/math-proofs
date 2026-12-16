module

public import KGen.Stability
public import KGen.Sanity_HairyK

/-!
  #27 `KGen.StabilityUnique`: Corollary A2(2) — Uniqueness of extremal `C_{2k}`-free graphs
  achieving `C.card = (2 * k - 1) * (Δ - k + 1)` (`k ≥ 3, Δ ≥ 5 * k - 1`), up to
  `SimpleGraph.Iso` (`≃g`) with `hairyKDelta k Δ`.

  Re-exports `KGen.c2kfree_strongClique_stability` via `public import KGen.Stability`
  and exports `KGen.c2kfree_strongClique_unique_extremal` with pure-Mathlib signature.
-/

namespace KGen

open SimpleGraph

@[expose] public section

private lemma nat_eq_implies_hbig {k Δ Ccard : ℕ}
    (hk : 3 ≤ k) (hΔ : 5 * k - 1 ≤ Δ)
    (heq : Ccard = (2 * k - 1) * (Δ - k + 1)) :
    (2 * k - 2) * Δ - (2 * k - 1) * (k - 1) + (5 * k - 1) ≤ Ccard := by
  have hk_sub_le : (2 * k - 1) * (k - 1) ≤ (2 * k - 2) * Δ := by
    have h1 : 2 * k - 1 ≤ 2 * (2 * k - 2) := by omega
    calc (2 * k - 1) * (k - 1) ≤ (2 * (2 * k - 2)) * (k - 1) := Nat.mul_le_mul_right _ h1
      _ = (2 * k - 2) * (2 * (k - 1)) := by rw [Nat.mul_comm 2 (2 * k - 2), Nat.mul_assoc]
      _ ≤ (2 * k - 2) * Δ := Nat.mul_le_mul_left _ (by omega)
  have hmul1 : (2 * k - 1) * (Δ - k + 1) + (2 * k - 1) * (k - 1) = (2 * k - 1) * Δ := by
    rw [← Nat.mul_add]; congr 1; omega
  have hmul2 : (2 * k - 1) * Δ = (2 * k - 2) * Δ + Δ := by
    rw [show 2 * k - 1 = (2 * k - 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
  omega

private lemma hairyKDelta_adj_iff' (k Δ : ℕ) (u v : Fin ((2 * k - 1) * (Δ + 3 - 2 * k))) :
    (hairyKDelta k Δ).Adj u v ↔
      u.1 ≠ v.1 ∧
        ((u.1 < 2 * k - 1 ∧ v.1 < 2 * k - 1) ∨
         (u.1 < 2 * k - 1 ∧ 2 * k - 1 ≤ v.1 ∧ v.1 % (2 * k - 1) = u.1) ∨
         (v.1 < 2 * k - 1 ∧ 2 * k - 1 ≤ u.1 ∧ u.1 % (2 * k - 1) = v.1)) := by
  change hairyKDeltaAdj k Δ u v = true ↔ _
  simp only [hairyKDeltaAdj, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq,
    or_assoc, and_assoc]

private lemma card_top_edgeFinset_coe {V : Type*} [Fintype V] [DecidableEq V]
    {U : Finset V} {k : ℕ} (hk : 3 ≤ k) (hUc : U.card = 2 * k - 1) :
    (⊤ : SimpleGraph U).edgeFinset.card = (2 * k - 1) * (k - 1) := by
  have hdeg : ∀ u : U, (⊤ : SimpleGraph U).degree u = 2 * k - 2 := fun u => by
    have hnbr : (⊤ : SimpleGraph U).neighborFinset u = Finset.univ.erase u := by
      ext v
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj, Finset.mem_erase,
        Finset.mem_univ, and_true, ne_eq]
      exact ne_comm
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr,
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_coe, hUc]
    omega
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (⊤ : SimpleGraph U)
  have htot : ∑ u : U, (⊤ : SimpleGraph U).degree u = 2 * ((2 * k - 1) * (k - 1)) := by
    rw [Finset.sum_congr rfl fun u _ => hdeg u, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, hUc, smul_eq_mul]
    have heven : 2 * k - 2 = 2 * (k - 1) := by omega
    rw [heven, Nat.mul_left_comm (2 * k - 1) 2 (k - 1)]
  omega

private lemma extremal_forcing_balance
    {k Δ C_in C_out S : ℕ} (hk : 3 ≤ k) (hΔ : 5 * k - 1 ≤ Δ)
    (hsum : C_in + C_out = (2 * k - 1) * (Δ - k + 1))
    (hCin : C_in ≤ (2 * k - 1) * (k - 1))
    (hCout : C_out ≤ S)
    (hS : S ≤ (2 * k - 1) * (Δ - (2 * k - 2))) :
    C_in = (2 * k - 1) * (k - 1) ∧ S = (2 * k - 1) * (Δ - (2 * k - 2)) := by
  have hsplit : (2 * k - 1) * (k - 1) + (2 * k - 1) * (Δ - (2 * k - 2)) =
      (2 * k - 1) * (Δ - k + 1) := by
    rw [← Nat.mul_add]; congr 1; omega
  omega

private lemma extremal_structure_exact
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : 5 * k - 1 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)
    (heq : C.card = (2 * k - 1) * (Δ - k + 1)) :
    ∃ U : Finset V, U.card = 2 * k - 1 ∧
      (∀ e ∈ C, ∃ u ∈ U, u ∈ e) ∧
      (∀ u ∈ U, ∀ v ∈ U, u ≠ v → s(u, v) ∈ C) ∧
      (∀ u ∈ U, (Finset.univ.filter fun w => w ∉ U ∧ s(u, w) ∈ C).card = Δ + 2 - 2 * k) ∧
      (∀ w ∉ U, ∀ u₁ ∈ U, ∀ u₂ ∈ U, s(u₁, w) ∈ C → s(u₂, w) ∈ C → u₁ = u₂) := by
  obtain ⟨U, hUc, _, hChit, hWdeg, hBdeg⟩ := c2kfree_strongClique_stability G hk hΔ hmax hC2k
    C hC_sub hC_dist (nat_eq_implies_hbig hk hΔ heq)
  let B : V → Finset V := fun u => Finset.univ.filter fun w => w ∉ U ∧ s(u, w) ∈ C
  let C_in := C.filter fun e => ∀ v ∈ e, v ∈ U
  let C_out := C.filter fun e => ¬ ∀ v ∈ e, v ∈ U
  let K_U := (⊤ : SimpleGraph U).edgeFinset.map
    ⟨Sym2.map Subtype.val, fun x y h => by
      rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
      simp only [Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Subtype.ext h1, Subtype.ext h2]
      · rw [Subtype.ext h1, Subtype.ext h2]
        exact Sym2.eq_swap⟩
  have hpart : C_in.card + C_out.card = C.card :=
    Finset.card_filter_add_card_filter_not (s := C) (p := fun e => ∀ v ∈ e, v ∈ U)
  have hCin_sub : C_in ⊆ K_U := fun e he => by
    obtain ⟨heC, hall⟩ := Finset.mem_filter.mp he
    rcases e with ⟨a, b⟩
    have hadj : G.Adj a b := hC_sub _ heC
    have haU : a ∈ U := hall a (Sym2.mem_mk_left a b)
    have hbU : b ∈ U := hall b (Sym2.mem_mk_right a b)
    refine Finset.mem_map.mpr ⟨s(⟨a, haU⟩, ⟨b, hbU⟩), ?_, rfl⟩
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
    exact fun h => G.ne_of_adj hadj (congrArg Subtype.val h)
  have hKU_card : K_U.card = (2 * k - 1) * (k - 1) := by
    rw [Finset.card_map, card_top_edgeFinset_coe hk hUc]
  have hCin_le : C_in.card ≤ (2 * k - 1) * (k - 1) :=
    (Finset.card_le_card hCin_sub).trans hKU_card.le
  have hCout_sub : C_out ⊆ U.biUnion (fun u => (B u).image (fun w => s(u, w))) := by
    intro e he
    obtain ⟨heC, hnot⟩ := Finset.mem_filter.mp he
    obtain ⟨u, huU, hue⟩ := hChit e heC
    rcases e with ⟨a, b⟩
    rcases Sym2.mem_iff.mp hue with hua | hub
    · have hbU : b ∉ U := fun hb => hnot fun v hv => by
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact hua ▸ huU
        · exact hb
      exact Finset.mem_biUnion.mpr ⟨u, huU, Finset.mem_image.mpr
        ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbU, by rw [hua]; exact heC⟩, by rw [hua]⟩⟩
    · have haU : a ∉ U := fun ha => hnot fun v hv => by
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact ha
        · exact hub ▸ huU
      exact Finset.mem_biUnion.mpr ⟨u, huU, Finset.mem_image.mpr
        ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haU, by rw [hub, Sym2.eq_swap]; exact heC⟩,
          by rw [hub, Sym2.eq_swap]⟩⟩
  have hCout_le : C_out.card ≤ ∑ u ∈ U, (B u).card :=
    (Finset.card_le_card hCout_sub).trans
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun u _ => Finset.card_image_le))
  have hSum_le : ∑ u ∈ U, (B u).card ≤ (2 * k - 1) * (Δ - (2 * k - 2)) := by
    calc ∑ u ∈ U, (B u).card ≤ ∑ _u ∈ U, (Δ - (2 * k - 2)) := Finset.sum_le_sum hBdeg
      _ = (2 * k - 1) * (Δ - (2 * k - 2)) := by rw [Finset.sum_const, hUc, smul_eq_mul]
  have hbal := extremal_forcing_balance hk hΔ (hpart.trans heq) hCin_le hCout_le hSum_le
  have hCin_eq : C_in = K_U :=
    Finset.eq_of_subset_of_card_le hCin_sub (by rw [hKU_card, hbal.1])
  have hUedges : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → s(u, v) ∈ C := fun u hu v hv huv => by
    have hmem : s(u, v) ∈ K_U := Finset.mem_map.mpr ⟨s(⟨u, hu⟩, ⟨v, hv⟩), by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
      exact fun h => huv (congrArg Subtype.val h), rfl⟩
    exact (Finset.mem_filter.mp (hCin_eq ▸ hmem)).1
  have hB_eq : ∀ u ∈ U, (B u).card = Δ + 2 - 2 * k := by
    have hsum_eq : ∑ u ∈ U, (B u).card = ∑ _u ∈ U, (Δ - (2 * k - 2)) := by
      rw [Finset.sum_const, hUc, smul_eq_mul, hbal.2]
    have hall := (Finset.sum_eq_sum_iff_of_le hBdeg).mp hsum_eq
    intro u hu; rw [hall u hu]; omega
  have huniq : ∀ w ∉ U, ∀ u₁ ∈ U, ∀ u₂ ∈ U, s(u₁, w) ∈ C → s(u₂, w) ∈ C → u₁ = u₂ :=
    fun w hw u₁ hu₁ u₂ hu₂ h1 h2 =>
      Finset.card_le_one.mp (hWdeg w hw) u₁ (Finset.mem_filter.mpr ⟨hu₁, hC_sub _ h1⟩)
        u₂ (Finset.mem_filter.mpr ⟨hu₂, hC_sub _ h2⟩)
  exact ⟨U, hUc, hChit, hUedges, hB_eq, huniq⟩

private lemma iso_hairyKDelta_of_structure
    {V : Type*} [Fintype V] [DecidableEq V]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : 5 * k - 1 ≤ Δ) (C : Finset (Sym2 V))
    (U : Finset V) (hUc : U.card = 2 * k - 1)
    (hChit : ∀ e ∈ C, ∃ u ∈ U, u ∈ e)
    (hUedges : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → s(u, v) ∈ C)
    (hBcard : ∀ u ∈ U, (Finset.univ.filter fun w => w ∉ U ∧ s(u, w) ∈ C).card = Δ + 2 - 2 * k)
    (huniq : ∀ w ∉ U, ∀ u₁ ∈ U, ∀ u₂ ∈ U, s(u₁, w) ∈ C → s(u₂, w) ∈ C → u₁ = u₂) :
    Nonempty (((SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).induce {v : V | ∃ w, s(v, w) ∈ C}) ≃g
      hairyKDelta k Δ) := by
  let c := 2 * k - 1
  let m := Δ + 2 - 2 * k
  have hc_pos : 0 < c := by omega
  have hm_pos : 0 < m := by omega
  have hΔm : Δ + 3 - 2 * k = m + 1 := by omega
  obtain ⟨eU0⟩ := Fintype.truncEquivFin U
  let eU : Fin c ≃ U :=
    (Fin.castOrderIso (by rw [Fintype.card_coe U, hUc] : Fintype.card U = c).symm).toEquiv.trans
      eU0.symm
  let B : U → Finset V := fun u => Finset.univ.filter fun w => w ∉ U ∧ s(u.1, w) ∈ C
  have heB_ex : ∀ u : U, Nonempty (Fin m ≃ B u) := fun u => by
    obtain ⟨eu0⟩ := Fintype.truncEquivFin (B u)
    exact ⟨(Fin.castOrderIso (by rw [Fintype.card_coe (B u), hBcard u.1 u.2] :
      Fintype.card (B u) = m).symm).toEquiv.trans eu0.symm⟩
  let eB : ∀ u : U, Fin m ≃ B u := fun u => Classical.choice (heB_ex u)
  let N := (2 * k - 1) * (Δ + 3 - 2 * k)
  let S : Set V := {v : V | ∃ w, s(v, w) ∈ C}
  have hq_lt : ∀ (i : Fin N), ¬ i.1 < c → i.1 / c - 1 < m := fun i hi => by
    have h1 : c ≤ i.1 := by omega
    have hq1 : 1 ≤ i.1 / c := Nat.div_pos h1 hc_pos
    have hN : i.1 < c * (m + 1) := by dsimp [c, N] at i ⊢; rw [← hΔm]; exact i.2
    have hq2 : i.1 / c < m + 1 := Nat.div_lt_of_lt_mul hN
    omega
  let φVal : Fin N → V := fun i =>
    if hi : i.1 < c then (eU ⟨i.1, hi⟩).1
    else (eB (eU ⟨i.1 % c, Nat.mod_lt i.1 hc_pos⟩) ⟨i.1 / c - 1, hq_lt i hi⟩).1
  have hφ_mem : ∀ i : Fin N, φVal i ∈ S := fun i => by
    dsimp [φVal, S]
    split_ifs with hi
    · let u := eU ⟨i.1, hi⟩
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [hBcard u.1 u.2]; exact hm_pos)
      exact ⟨w, (Finset.mem_filter.mp hw).2.2⟩
    · let u := eU ⟨i.1 % c, Nat.mod_lt i.1 hc_pos⟩
      let w := eB u ⟨i.1 / c - 1, hq_lt i hi⟩
      exact ⟨u.1, Sym2.eq_swap ▸ (Finset.mem_filter.mp w.2).2.2⟩
  let φ : Fin N → S := fun i => ⟨φVal i, hφ_mem i⟩
  have eB_eq : ∀ {u₁ u₂ : U} {a b : Fin m}, u₁ = u₂ → (eB u₁ a).1 = (eB u₂ b).1 → a = b := by
    rintro u₁ _ a b rfl h; exact (eB u₁).injective (Subtype.ext h)
  have eB_val : ∀ {u₁ u₂ : U} {a b : Fin m}, u₁ = u₂ → a = b → (eB u₁ a).1 = (eB u₂ b).1 := by
    rintro u₁ _ a _ rfl rfl; rfl
  have hφ_inj : Function.Injective φVal := fun i j hij => by
    dsimp [φVal] at hij
    by_cases hi : i.1 < c <;> by_cases hj : j.1 < c
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact Fin.ext (congrArg (Fin.val : Fin c → ℕ) (eU.injective (Subtype.ext hij)))
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact absurd (hij ▸ (eU ⟨i.1, hi⟩).2)
        (Finset.mem_filter.mp (eB (eU ⟨j.1 % c, Nat.mod_lt j.1 hc_pos⟩) ⟨j.1 / c - 1, hq_lt j hj⟩).2).2.1
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact absurd (hij.symm ▸ (eU ⟨j.1, hj⟩).2)
        (Finset.mem_filter.mp (eB (eU ⟨i.1 % c, Nat.mod_lt i.1 hc_pos⟩) ⟨i.1 / c - 1, hq_lt i hi⟩).2).2.1
    · simp only [hi, hj, ↓reduceDIte] at hij
      let u₁ := eU ⟨i.1 % c, Nat.mod_lt i.1 hc_pos⟩
      let u₂ := eU ⟨j.1 % c, Nat.mod_lt j.1 hc_pos⟩
      have h1 := Finset.mem_filter.mp (eB u₁ ⟨i.1 / c - 1, hq_lt i hi⟩).2
      have h2 := Finset.mem_filter.mp (eB u₂ ⟨j.1 / c - 1, hq_lt j hj⟩).2
      have hu12 : u₁ = u₂ :=
        Subtype.ext (huniq _ h1.2.1 u₁.1 u₁.2 u₂.1 u₂.2 h1.2.2 (hij ▸ h2.2.2))
      have hmod : i.1 % c = j.1 % c := congrArg (Fin.val : Fin c → ℕ) (eU.injective hu12)
      have hdiv_eq : i.1 / c - 1 = j.1 / c - 1 :=
        congrArg (Fin.val : Fin m → ℕ) (eB_eq hu12 hij)
      have hq1 : 1 ≤ i.1 / c := Nat.div_pos (by omega) hc_pos
      have hq2 : 1 ≤ j.1 / c := Nat.div_pos (by omega) hc_pos
      have hdiv : i.1 / c = j.1 / c := by omega
      exact Fin.ext <|
        (Nat.div_add_mod i.1 c).symm.trans <| by rw [hdiv, hmod, Nat.div_add_mod]
  have hφ_surj : Function.Surjective φ := fun ⟨v, hvS⟩ => by
    by_cases hvU : v ∈ U
    · let idx := eU.symm ⟨v, hvU⟩
      have hiN : idx.1 < N := by
        dsimp [N]; exact lt_of_lt_of_le idx.2 (Nat.le_mul_of_pos_right c (show 0 < Δ + 3 - 2 * k by omega))
      refine ⟨⟨idx.1, hiN⟩, Subtype.ext ?_⟩
      change φVal ⟨idx.1, hiN⟩ = v
      have hlt : idx.1 < c := idx.2
      dsimp [φVal]
      rw [dif_pos hlt]
      exact congrArg Subtype.val (eU.apply_symm_apply ⟨v, hvU⟩)
    · obtain ⟨w, hvw⟩ := hvS
      have hwU : w ∈ U := by
        obtain ⟨u, huU, hu_in⟩ := hChit s(v, w) hvw
        rcases Sym2.mem_iff.mp hu_in with rfl | rfl
        · exact absurd huU hvU
        · exact huU
      have hvBw : v ∈ B ⟨w, hwU⟩ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvU, Sym2.eq_swap ▸ hvw⟩
      let idx := eU.symm ⟨w, hwU⟩
      let jdx := (eB ⟨w, hwU⟩).symm ⟨v, hvBw⟩
      have hi_lt : c * (jdx.1 + 1) + idx.1 < N := by
        have hj : jdx.1 + 2 ≤ Δ + 3 - 2 * k := by have := jdx.2; omega
        have hj2 : jdx.1 + 2 = (jdx.1 + 1) + 1 := by omega
        calc c * (jdx.1 + 1) + idx.1 < c * (jdx.1 + 1) + c := Nat.add_lt_add_left idx.2 _
          _ = c * (jdx.1 + 2) := by rw [hj2, Nat.mul_add c (jdx.1 + 1) 1, Nat.mul_one]
          _ ≤ c * (Δ + 3 - 2 * k) := Nat.mul_le_mul_left c hj
      refine ⟨⟨c * (jdx.1 + 1) + idx.1, hi_lt⟩, Subtype.ext ?_⟩
      change φVal ⟨c * (jdx.1 + 1) + idx.1, hi_lt⟩ = v
      have hmul : c ≤ c * (jdx.1 + 1) := Nat.le_mul_of_pos_right c (show 0 < jdx.1 + 1 by omega)
      have hge : ¬ (c * (jdx.1 + 1) + idx.1 < c) := by omega
      dsimp [φVal]
      rw [dif_neg hge]
      have hmod : (c * (jdx.1 + 1) + idx.1) % c = idx.1 := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt idx.2]
      have hdiv : (c * (jdx.1 + 1) + idx.1) / c = jdx.1 + 1 := by
        rw [Nat.mul_add_div hc_pos, Nat.div_eq_of_lt idx.2, Nat.add_zero]
      have hu_eq : eU ⟨(c * (jdx.1 + 1) + idx.1) % c, Nat.mod_lt _ hc_pos⟩ = ⟨w, hwU⟩ := by
        rw [show (⟨(c * (jdx.1 + 1) + idx.1) % c, Nat.mod_lt _ hc_pos⟩ : Fin c) = idx from Fin.ext hmod]
        exact eU.apply_symm_apply ⟨w, hwU⟩
      have hj_eq : (⟨(c * (jdx.1 + 1) + idx.1) / c - 1,
          hq_lt ⟨c * (jdx.1 + 1) + idx.1, hi_lt⟩ hge⟩ : Fin m) = jdx :=
        Fin.ext (by dsimp only; omega)
      rw [eB_val hu_eq hj_eq]
      exact congrArg Subtype.val ((eB ⟨w, hwU⟩).apply_symm_apply ⟨v, hvBw⟩)
  have hadj : ∀ i j : Fin N,
      (hairyKDelta k Δ).Adj i j ↔
      ((SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).induce S).Adj (φ i) (φ j) := fun i j => by
    rw [hairyKDelta_adj_iff']
    change _ ↔ (SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).Adj (φVal i) (φVal j)
    rw [SimpleGraph.fromEdgeSet_adj]
    simp only [Finset.mem_coe, ne_eq]
    have hne_iff : i.1 ≠ j.1 ↔ φVal i ≠ φVal j :=
      ⟨fun h1 h2 => h1 (congrArg Fin.val (hφ_inj h2)), fun h1 h2 => h1 (by rw [Fin.ext h2])⟩
    constructor
    · rintro ⟨hij, hcase⟩
      refine ⟨?_, hne_iff.mp hij⟩
      rcases hcase with ⟨hi, hj⟩ | ⟨hi, hj, hmod⟩ | ⟨hj, hi, hmod⟩
      · dsimp [φVal]; rw [dif_pos hi, dif_pos hj]
        exact hUedges _ (eU ⟨i.1, hi⟩).2 _ (eU ⟨j.1, hj⟩).2
          (fun h => hij (congrArg (Fin.val : Fin c → ℕ) (eU.injective (Subtype.ext h))))
      · have hnot : ¬ j.1 < c := by omega
        dsimp [φVal]; rw [dif_pos hi, dif_neg hnot]
        let u2 := eU ⟨j.1 % c, Nat.mod_lt j.1 hc_pos⟩
        rw [show eU ⟨i.1, hi⟩ = u2 from congrArg eU (Fin.ext hmod.symm)]
        exact (Finset.mem_filter.mp (eB u2 ⟨j.1 / c - 1, hq_lt j hnot⟩).2).2.2
      · have hnot : ¬ i.1 < c := by omega
        dsimp [φVal]; rw [dif_neg hnot, dif_pos hj]
        let u1 := eU ⟨i.1 % c, Nat.mod_lt i.1 hc_pos⟩
        rw [show eU ⟨j.1, hj⟩ = u1 from congrArg eU (Fin.ext hmod.symm)]
        exact Sym2.eq_swap ▸ (Finset.mem_filter.mp (eB u1 ⟨i.1 / c - 1, hq_lt i hnot⟩).2).2.2
    · rintro ⟨hmemC, hij_val⟩
      refine ⟨hne_iff.mpr hij_val, ?_⟩
      by_cases hi : i.1 < c <;> by_cases hj : j.1 < c
      · exact Or.inl ⟨hi, hj⟩
      · dsimp [φVal] at hmemC; rw [dif_pos hi, dif_neg hj] at hmemC
        let u1 := eU ⟨i.1, hi⟩
        let u2 := eU ⟨j.1 % c, Nat.mod_lt j.1 hc_pos⟩
        have hB2 := Finset.mem_filter.mp (eB u2 ⟨j.1 / c - 1, hq_lt j hj⟩).2
        have hu12 : u1.1 = u2.1 := huniq _ hB2.2.1 u1.1 u1.2 u2.1 u2.2 hmemC hB2.2.2
        have hmod : j.1 % c = i.1 :=
          congrArg (Fin.val : Fin c → ℕ) (eU.injective (Subtype.ext hu12.symm))
        exact Or.inr (Or.inl ⟨hi, by omega, hmod⟩)
      · dsimp [φVal] at hmemC; rw [dif_neg hi, dif_pos hj] at hmemC
        let u1 := eU ⟨i.1 % c, Nat.mod_lt i.1 hc_pos⟩
        let u2 := eU ⟨j.1, hj⟩
        have hB1 := Finset.mem_filter.mp (eB u1 ⟨i.1 / c - 1, hq_lt i hi⟩).2
        have hu12 : u1.1 = u2.1 := huniq _ hB1.2.1 u1.1 u1.2 u2.1 u2.2 hB1.2.2 (Sym2.eq_swap ▸ hmemC)
        have hmod : i.1 % c = j.1 :=
          congrArg (Fin.val : Fin c → ℕ) (eU.injective (Subtype.ext hu12))
        exact Or.inr (Or.inr ⟨hj, by omega, hmod⟩)
      · dsimp [φVal] at hmemC; rw [dif_neg hi, dif_neg hj] at hmemC
        obtain ⟨u, huU, hu_in⟩ := hChit _ hmemC
        rcases Sym2.mem_iff.mp hu_in with h_eq | h_eq
        · exact absurd (h_eq ▸ huU)
            (Finset.mem_filter.mp (eB (eU ⟨i.1 % c, Nat.mod_lt i.1 hc_pos⟩) ⟨i.1 / c - 1, hq_lt i hi⟩).2).2.1
        · exact absurd (h_eq ▸ huU)
            (Finset.mem_filter.mp (eB (eU ⟨j.1 % c, Nat.mod_lt j.1 hc_pos⟩) ⟨j.1 / c - 1, hq_lt j hj⟩).2).2.1
  let e : Fin N ≃ S := Equiv.ofBijective φ
    ⟨fun a b h => hφ_inj (congrArg Subtype.val h), hφ_surj⟩
  let iso : hairyKDelta k Δ ≃g (SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).induce S :=
    { toEquiv := e, map_rel_iff' := fun {a b} => (hadj a b).symm }
  exact Nonempty.intro iso.symm

/-- **Corollary A2(2) — Exact Extremal Uniqueness (`k ≥ 3, Δ ≥ 5k - 1`):**
    Every `C_{2k}`-free graph `G` with `G.maxDegree ≤ Δ` containing a strong clique `C` of exact
    size `(2 * k - 1) * (Δ - k + 1)` has `fromEdgeSet C` induced on its non-isolated vertices
    graph-isomorphic (`≃g`) to `hairyKDelta k Δ`. -/
theorem c2kfree_strongClique_unique_extremal
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : 5 * k - 1 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)
    (heq : C.card = (2 * k - 1) * (Δ - k + 1)) :
    Nonempty (((SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).induce {v : V | ∃ w, s(v, w) ∈ C}) ≃g
      hairyKDelta k Δ) := by
  let _ : DecidableEq V := Classical.decEq V
  obtain ⟨U, hUc, hChit, hUedges, hBcard, huniq⟩ :=
    extremal_structure_exact G hk hΔ hmax hC2k C hC_sub hC_dist heq
  exact iso_hairyKDelta_of_structure hk hΔ C U hUc hChit hUedges hBcard huniq

end

end KGen
