module

public import KGLow.Woodall_OpenSeg

/-!
  #4b `KGLow.Woodall_VineCore`: Immediate boundary cases and overlapping Case B
  (8-line Min-Gap 2-Opt) of Lemma W4 (`PROOF_R1.md` §2.5).
-/

namespace KGLow

open SimpleGraph

@[expose] public section

/-- If `|S₁| = |S₂| = 1`, 2-connectivity of `F - P[1]` gives a simple cycle through `P[0], P[1], P[2]`. -/
private lemma two_connected_single_edge_cycle {W : Type*} [Fintype W] {F : SimpleGraph W}
    (h2 : IsTwoConnected F) {P : List W} (hP : IsPathList F P) (hlen3 : 3 ≤ P.length) :
    ∃ L : List W, IsCycleList F L ∧ 3 ≤ L.length := by
  classical
  let S : Set W := {x : W | x ≠ P[1]}
  have hne01 : P[0] ≠ P[1] := fun h => by have := (hP.2.1.getElem_inj_iff).mp h; omega
  have hne21 : P[2] ≠ P[1] := fun h => by have := (hP.2.1.getElem_inj_iff).mp h; omega
  have hne02 : P[0] ≠ P[2] := fun h => by have := (hP.2.1.getElem_inj_iff).mp h; omega
  obtain ⟨w⟩ := h2.2.2 P[1] ⟨P[0], hne01⟩ ⟨P[2], hne21⟩
  let f : F.induce S ↪g F := SimpleGraph.Embedding.induce S
  let q := w.bypass.map f.toHom
  have hq_path : q.IsPath := w.bypass_isPath.map f.injective
  have hq_ne : P[1] ∉ q.support := by
    dsimp only [q]
    rw [SimpleGraph.Walk.support_map]
    intro hmem
    rcases List.mem_map.mp hmem with ⟨⟨z, hz⟩, _, hzeq⟩
    exact hz (by simpa [f] using hzeq)
  have hq_len : 2 ≤ q.support.length := by
    rw [SimpleGraph.Walk.length_support]
    have hpos_aux : ∀ {u v : W} (p : F.Walk u v), u ≠ v → 0 < p.length := fun p h => by
      cases p with
      | nil => exact absurd rfl h
      | cons _ _ => simp
    have hq_pos : 0 < q.length := hpos_aux q hne02
    omega
  have hlenL : 3 ≤ (P[1] :: q.support).length := by rw [List.length_cons]; omega
  refine ⟨P[1] :: q.support,
    ⟨hlenL, List.nodup_cons.mpr ⟨hq_ne, hq_path.support_nodup⟩, ?_, ?_⟩,
    hlenL⟩
  · have h10 : F.Adj P[1] P[0] := (List.isChain_iff_getElem.mp hP.2.2 0 (by omega)).symm
    exact List.IsChain.cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil q)
      (walk_support_isChain q) (by rw [SimpleGraph.Walk.head_support]; exact h10)
  · intro hne
    have hlast : (P[1] :: q.support).getLast hne = P[2] := by
      rw [List.getLast_cons (SimpleGraph.Walk.support_ne_nil q)]
      exact SimpleGraph.Walk.getLast_support q
    rw [hlast]
    exact (List.isChain_iff_getElem.mp hP.2.2 1 (by omega)).symm

/-- Immediate boundary cases of Lemma W4 (`r = p - 1`, `ℓ = 0`, `|S₁| ≤ 1`, or `|S₂| ≤ 1`). -/
lemma two_connected_boundary_cycle {W : Type*} [Fintype W] {F : SimpleGraph W}
    (h2 : IsTwoConnected F) {P : List W} (hP : IsPathList F P) (hlen3 : 3 ≤ P.length)
    {S₁ S₂ : Finset ℕ} (hS₁_ne : S₁.Nonempty) (hS₂_ne : S₂.Nonempty)
    (hS₁_sub : ∀ i ∈ S₁, 1 ≤ i ∧ i < P.length)
    (hS₁_adj : ∀ i (hi : i ∈ S₁), F.Adj (P[0]'(by omega)) (P[i]'(hS₁_sub i hi).2))
    (hS₂_sub : ∀ j ∈ S₂, j + 1 < P.length)
    (hS₂_adj : ∀ j (hj : j ∈ S₂),
      F.Adj (P[P.length - 1]'(by omega)) (P[j]'(Nat.lt_of_succ_lt (hS₂_sub j hj))))
    (hcase : S₁.max' hS₁_ne = P.length - 1 ∨ S₂.min' hS₂_ne = 0 ∨ S₁.card ≤ 1 ∨ S₂.card ≤ 1) :
    ∃ L : List W, IsCycleList F L ∧ min P.length (S₁.card + S₂.card) ≤ L.length := by
  let r := S₁.max' hS₁_ne
  let ℓ := S₂.min' hS₂_ne
  have hrS₁ : r ∈ S₁ := Finset.max'_mem S₁ hS₁_ne
  have hℓS₂ : ℓ ∈ S₂ := Finset.min'_mem S₂ hS₂_ne
  rcases hcase with hr_end | hℓ_0 | hS₁_1 | hS₂_1
  · refine ⟨P, ⟨hlen3, hP.2.1, hP.2.2, fun h => ?_⟩, min_le_left _ _⟩
    rw [List.getLast_eq_getElem h, List.head_eq_getElem_zero]
    have hadj := hS₁_adj r hrS₁
    simp only [r, hr_end] at hadj
    exact hadj.symm
  · refine ⟨P, ⟨hlen3, hP.2.1, hP.2.2, fun h => ?_⟩, min_le_left _ _⟩
    rw [List.getLast_eq_getElem h, List.head_eq_getElem_zero]
    have hadj := hS₂_adj ℓ hℓS₂
    simpa [ℓ, hℓ_0] using hadj
  · by_cases hS₂_1 : S₂.card ≤ 1
    · obtain ⟨L, hL, hL3⟩ := two_connected_single_edge_cycle h2 hP hlen3
      exact ⟨L, hL, (min_le_right _ _).trans (by omega)⟩
    · have hℓ_lt : ℓ + 2 < P.length := by
        by_contra hge
        have hsub : S₂ ⊆ {P.length - 2} := fun j hj => Finset.mem_singleton.mpr (by
          have hjb := hS₂_sub j hj; have hle := Finset.min'_le S₂ j hj; omega)
        have := Finset.card_le_card hsub; simp at this; omega
      have hLlen : (pathSegOpen P ℓ P.length).length = P.length - ℓ :=
        pathSegOpen_length P (by omega) le_rfl
      refine ⟨pathSegOpen P ℓ P.length, ⟨by omega, pathSegOpen_nodup hP.2.1 ℓ P.length,
        pathSegOpen_isChain hP.2.2 ℓ P.length, fun h => ?_⟩, ?_⟩
      · rw [List.head_eq_getElem_zero, List.getLast_eq_getElem h]
        have hidx0 : 0 < (pathSegOpen P ℓ P.length).length := by omega
        have hidxL : (pathSegOpen P ℓ P.length).length - 1 < (pathSegOpen P ℓ P.length).length := by
          omega
        rw [pathSegOpen_getElem P hidx0, pathSegOpen_getElem P hidxL]
        have hi0 : ℓ + 0 = ℓ := by omega
        have hi1 : ℓ + ((pathSegOpen P ℓ P.length).length - 1) = P.length - 1 := by omega
        simpa [hi0, hi1] using hS₂_adj ℓ hℓS₂
      · refine (min_le_right _ _).trans ?_
        have hsub : S₂ ⊆ Finset.Ico ℓ (P.length - 1) := fun j hj =>
          Finset.mem_Ico.mpr ⟨Finset.min'_le S₂ j hj, Nat.lt_sub_of_add_lt (hS₂_sub j hj)⟩
        have hcard := Finset.card_le_card hsub; rw [Nat.card_Ico] at hcard; omega
  · by_cases hS₁_1 : S₁.card ≤ 1
    · obtain ⟨L, hL, hL3⟩ := two_connected_single_edge_cycle h2 hP hlen3
      exact ⟨L, hL, (min_le_right _ _).trans (by omega)⟩
    · have hr_ge : 2 ≤ r := by
        by_contra hlt
        have hsub : S₁ ⊆ {1} := fun i hi => Finset.mem_singleton.mpr (by
          have := hS₁_sub i hi; have := Finset.le_max' S₁ i hi; omega)
        have := Finset.card_le_card hsub; simp at this; omega
      have hr_lt : r < P.length := (hS₁_sub r hrS₁).2
      have hLlen : (pathSegOpen P 0 (r + 1)).length = r + 1 :=
        pathSegOpen_length P (Nat.zero_le _) (by omega)
      refine ⟨pathSegOpen P 0 (r + 1), ⟨by omega, pathSegOpen_nodup hP.2.1 0 (r + 1),
        pathSegOpen_isChain hP.2.2 0 (r + 1), fun h => ?_⟩, ?_⟩
      · rw [List.head_eq_getElem_zero, List.getLast_eq_getElem h]
        have hidx0 : 0 < (pathSegOpen P 0 (r + 1)).length := by omega
        have hidxL : (pathSegOpen P 0 (r + 1)).length - 1 < (pathSegOpen P 0 (r + 1)).length := by
          omega
        rw [pathSegOpen_getElem P hidx0, pathSegOpen_getElem P hidxL]
        have hi1 : 0 + ((pathSegOpen P 0 (r + 1)).length - 1) = r := by omega
        simpa [hi1] using (hS₁_adj r hrS₁).symm
      · refine (min_le_right _ _).trans ?_
        have hsub : S₁ ⊆ Finset.Ico 1 (r + 1) := fun i hi =>
          Finset.mem_Ico.mpr ⟨(hS₁_sub i hi).1, Nat.lt_succ_of_le (Finset.le_max' S₁ i hi)⟩
        have hcard := Finset.card_le_card hsub; rw [Nat.card_Ico] at hcard; omega

/-- **Case B of Lemma W4 (8-line Min-Gap 2-Opt):** when `ℓ < r`, produces a simple cycle of
length `≥ min P.length (S₁.card + S₂.card)`. -/
lemma two_connected_caseB {W : Type*} {F : SimpleGraph W} {P : List W}
    (hP : IsPathList F P) (hlen3 : 3 ≤ P.length) {S₁ S₂ : Finset ℕ}
    (hS₁_ne : S₁.Nonempty) (hS₂_ne : S₂.Nonempty)
    (hS₁_sub : ∀ i ∈ S₁, 1 ≤ i ∧ i < P.length)
    (hS₁_adj : ∀ i (hi : i ∈ S₁), F.Adj (P[0]'(by omega)) (P[i]'(hS₁_sub i hi).2))
    (hS₂_sub : ∀ j ∈ S₂, j + 1 < P.length)
    (hS₂_adj : ∀ j (hj : j ∈ S₂),
      F.Adj (P[P.length - 1]'(by omega)) (P[j]'(Nat.lt_of_succ_lt (hS₂_sub j hj))))
    (hr_hi : S₁.max' hS₁_ne < P.length - 1) (hℓ_lo : 1 ≤ S₂.min' hS₂_ne)
    (hoverlap : S₂.min' hS₂_ne < S₁.max' hS₁_ne) :
    ∃ L : List W, IsCycleList F L ∧ min P.length (S₁.card + S₂.card) ≤ L.length := by
  let assemble (j i : ℕ) (hj1 : 1 ≤ j) (hji : j < i) (hi_lt : i + 1 < P.length)
      (hjS : j ∈ S₂) (hiS : i ∈ S₁) :
      ∃ L : List W, IsCycleList F L ∧ L.length = P.length - i + j + 1 := by
    let L₁ := pathSegOpen P 0 (j + 1)
    let L₂ := pathSegOpenRev P (i - 1) (P.length - 1)
    have hL₁_len : L₁.length = j + 1 := pathSegOpen_length P (Nat.zero_le _) (by omega)
    have hL₂_len : L₂.length = P.length - i := by
      rw [pathSegOpenRev_length P (by omega) (by omega)]; omega
    have hnd : (L₁ ++ L₂).Nodup := by
      rw [List.nodup_append]
      refine ⟨pathSegOpen_nodup hP.2.1 0 (j + 1), pathSegOpenRev_nodup hP.2.1 _ _,
        fun z₁ hz1 z₂ hz2 hEq => ?_⟩
      rw [mem_pathSegOpen_iff P (Nat.zero_le _) (by omega)] at hz1
      rw [mem_pathSegOpenRev_iff P (by omega) (by omega)] at hz2
      rcases hz1 with ⟨a, _, _, haj, heq1⟩; rcases hz2 with ⟨b, _, hbi, _, heq2⟩
      have := (hP.2.1.getElem_inj_iff).mp (heq1.symm.trans (hEq.trans heq2)); omega
    have hw₁ : IsOpenWalk F (P[0]'(by omega)) (P[P.length - 1]'(by omega)) L₁ := by
      have hpos : 0 < L₁.length := by rw [hL₁_len]; omega
      have hne : L₁ ≠ [] := List.ne_nil_of_length_pos hpos
      refine ⟨pathSegOpen_isChain hP.2.2 0 (j + 1), Or.inr ⟨hne, ?_, ?_⟩⟩
      · rw [List.head_eq_getElem_zero, pathSegOpen_getElem P (show 0 < L₁.length from hpos)]
      · have hidxL : L₁.length - 1 < L₁.length := Nat.sub_lt hpos Nat.one_pos
        rw [List.getLast_eq_getElem hne, pathSegOpen_getElem P hidxL]
        have hi0 : 0 + (L₁.length - 1) = j := by omega
        simpa [hi0] using (hS₂_adj j hjS).symm
    have hw₂ : IsOpenWalk F (P[P.length - 1]'(by omega)) (P[0]'(by omega)) L₂ := by
      obtain ⟨hne, hh, hl⟩ := pathSegOpenRev_ends P (u := i - 1) (w := P.length - 1) (by omega) (by omega)
      refine ⟨pathSegOpenRev_isChain hP.2.2 _ _, Or.inr ⟨hne, hh, ?_⟩⟩
      rw [hl]
      have hii : i - 1 + 1 = i := by omega
      simpa [hii] using (hS₁_adj i hiS).symm
    refine ⟨L₁ ++ L₂,
      isCycleList_of_isOpenWalk_self (isOpenWalk_append hw₁ hw₂) hnd (by rw [List.length_append]; omega), ?_⟩
    rw [List.length_append, hL₁_len, hL₂_len]; omega
  by_cases hadj : ∃ k ∈ S₂, k + 1 ∈ S₁
  · rcases hadj with ⟨k, hkS₂, hk1S₁⟩
    have hk1 : 1 ≤ k := (hℓ_lo).trans (Finset.min'_le S₂ k hkS₂)
    have hk_hi : k + 1 + 1 < P.length := by
      have := Finset.le_max' S₁ (k + 1) hk1S₁; omega
    obtain ⟨L, hL, hlen⟩ := assemble k (k + 1) hk1 (Nat.lt_succ_self k) hk_hi hkS₂ hk1S₁
    exact ⟨L, hL, (min_le_left _ _).trans (by omega)⟩
  · let pairs := (S₂ ×ˢ S₁).filter (fun q => q.1 < q.2)
    have hpair0 : (S₂.min' hS₂_ne, S₁.max' hS₁_ne) ∈ pairs :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.min'_mem S₂ hS₂_ne, Finset.max'_mem S₁ hS₁_ne⟩, hoverlap⟩
    obtain ⟨⟨j, i⟩, hji_mem, hmin⟩ := Finset.exists_min_image pairs (fun q => q.2 - q.1) ⟨_, hpair0⟩
    have hji_mem' := Finset.mem_filter.mp hji_mem
    have hjS₂ : j ∈ S₂ := (Finset.mem_product.mp hji_mem'.1).1
    have hiS₁ : i ∈ S₁ := (Finset.mem_product.mp hji_mem'.1).2
    have hji : j < i := hji_mem'.2
    have hnot1 : j + 1 ≠ i := fun h => hadj ⟨j, hjS₂, h ▸ hiS₁⟩
    have hj1 : 1 ≤ j := hℓ_lo.trans (Finset.min'_le S₂ j hjS₂)
    have hi_lt : i + 1 < P.length := by have := Finset.le_max' S₁ i hiS₁; omega
    let B := S₂.image (· + 1)
    have hdisj : Disjoint S₁ B := Finset.disjoint_right.mpr fun x hxB hxS₁ => by
      rcases Finset.mem_image.mp hxB with ⟨k, hk, rfl⟩; exact hadj ⟨k, hk, hxS₁⟩
    have hsub : S₁ ∪ B ⊆ Finset.Ico 1 P.length \ Finset.Ico (j + 2) i := by
      intro x hx
      rw [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_Ico]
      rcases Finset.mem_union.mp hx with hxS₁ | hxB
      · refine ⟨hS₁_sub x hxS₁, fun hI => ?_⟩
        have hx_mem : (j, x) ∈ pairs :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hjS₂, hxS₁⟩, by omega⟩
        have := hmin (j, x) hx_mem; omega
      · rcases Finset.mem_image.mp hxB with ⟨k, hkS₂, rfl⟩
        refine ⟨⟨by have := hℓ_lo.trans (Finset.min'_le S₂ k hkS₂); omega, hS₂_sub k hkS₂⟩, fun hI => ?_⟩
        have hk_mem : (k, i) ∈ pairs :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hkS₂, hiS₁⟩, by omega⟩
        have := hmin (k, i) hk_mem; omega
    have hcard := Finset.card_le_card hsub
    have hIsub : Finset.Ico (j + 2) i ⊆ Finset.Ico 1 P.length := Finset.Ico_subset_Ico (by omega) (by omega)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hIsub, Nat.card_Ico, Nat.card_Ico] at hcard
    have hB_card : B.card = S₂.card := Finset.card_image_of_injective S₂ fun _ _ h => Nat.succ.inj h
    obtain ⟨L, hL, hlen⟩ := assemble j i hj1 hji hi_lt hjS₂ hiS₁
    exact ⟨L, hL, (min_le_right _ _).trans (by omega)⟩

end

end KGLow
