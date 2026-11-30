module

public import KGLow.Woodall_Vine

/-!
  #5a `KGLow.Woodall_Dirac`: Induced-subgraph cycle & edge-split helpers and
  **Corollary W5 (`dirac_two_connected_cycle`, Dirac 1952)** (`PROOF_R1.md` §2.6).
-/

namespace KGLow

open SimpleGraph

@[expose] public section

lemma isCycle_induce_of_subset {W : Type*} {F : SimpleGraph W} {S : Set W}
    {u : S} {p : (F.induce S).Walk u u} (hp : p.IsCycle) :
    ∃ (u' : W) (q : F.Walk u' u'), q.IsCycle ∧ q.length = p.length := by
  let f : F.induce S ↪g F := SimpleGraph.Embedding.induce S
  exact ⟨u.1, p.map f.toHom, hp.map f.injective, SimpleGraph.Walk.length_map _ _⟩

lemma card_edgeFinset_induce_split {W : Type*} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) [DecidableRel F.Adj] (S₁ S₂ : Finset W)
    (hsplit : ∀ e ∈ F.edgeFinset, (e.toFinset ⊆ S₁ ∧ ¬ e.toFinset ⊆ S₂) ∨
      (e.toFinset ⊆ S₂ ∧ ¬ e.toFinset ⊆ S₁)) :
    (F.induce (S₁ : Set W)).edgeFinset.card + (F.induce (S₂ : Set W)).edgeFinset.card =
      F.edgeFinset.card := by
  rw [← SimpleGraph.card_filter_edgeFinset_toFinset_subset (G := F) S₁,
      ← SimpleGraph.card_filter_edgeFinset_toFinset_subset (G := F) S₂]
  have hpart := Finset.card_filter_add_card_filter_not (s := F.edgeFinset) (p := fun e => e.toFinset ⊆ S₁)
  have heq : (F.edgeFinset.filter fun e => ¬ e.toFinset ⊆ S₁) =
      (F.edgeFinset.filter fun e => e.toFinset ⊆ S₂) := by
    ext e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨he, hnot⟩
      rcases hsplit e he with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact absurd h1 hnot
      · exact ⟨he, h2⟩
    · rintro ⟨he, h2⟩
      rcases hsplit e he with ⟨_, hnot2⟩ | ⟨_, hnot1⟩
      · exact absurd h2 hnot2
      · exact ⟨he, hnot1⟩
  rw [← heq]
  exact hpart

/-- **Corollary W5 (Dirac's 2-Connected Cycle Theorem, 1952):** every 2-connected finite graph
on `n ≥ 3` vertices with minimum degree `≥ s ≥ 2` contains a simple cycle of length `≥ min n (2 * s)`. -/
theorem dirac_two_connected_cycle {W : Type*} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) [DecidableRel F.Adj] (h2 : IsTwoConnected F)
    {s : ℕ} (hs2 : 2 ≤ s) (hdeg : ∀ v : W, s ≤ F.degree v) :
    ∃ (u : W) (p : F.Walk u u), p.IsCycle ∧ min (Fintype.card W) (2 * s) ≤ p.length := by
  classical
  have hneW : (Finset.univ : Finset W).Nonempty := by
    rw [Finset.univ_nonempty_iff, ← Fintype.card_pos_iff]; have := h2.1; omega
  obtain ⟨P, hP_in, hP_max⟩ := exists_longest_pathListIn F hneW
  have hP : IsPathList F P := hP_in.1
  have hP_pos : 0 < P.length := hP.1
  have hnbr0 : ∀ w ∈ F.neighborFinset (P[0]'hP_pos), w ∈ P := by
    intro w hw
    by_contra hn
    have hadj : F.Adj w (P[0]'hP_pos) := ((F.mem_neighborFinset _ _).mp hw).symm
    have hnd : (w :: P).Nodup := List.nodup_cons.mpr ⟨hn, hP.2.1⟩
    have hch : (w :: P).IsChain F.Adj :=
      List.IsChain.cons_of_ne_nil (List.ne_nil_of_length_pos hP_pos) hP.2.2
        (by rw [List.head_eq_getElem_zero]; exact hadj)
    have hlen := hP_max (w :: P) ⟨⟨by simp, hnd, hch⟩, fun _ _ => Finset.mem_univ _⟩
    simp at hlen
  have hnbrE : ∀ w ∈ F.neighborFinset (P[P.length - 1]'(Nat.sub_lt hP_pos Nat.one_pos)), w ∈ P := by
    intro w hw
    by_contra hn
    have hrev := isPathList_reverse hP
    have hadj : F.Adj w (P[P.length - 1]'(Nat.sub_lt hP_pos Nat.one_pos)) :=
      ((F.mem_neighborFinset _ _).mp hw).symm
    have hneP : P ≠ [] := List.ne_nil_of_length_pos hP_pos
    have hrev_ne : P.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hneP
    have hhd : P.reverse.head hrev_ne = P[P.length - 1]'(Nat.sub_lt hP_pos Nat.one_pos) := by
      rw [List.head_reverse hrev_ne, List.getLast_eq_getElem hneP]
    have hnd : (w :: P.reverse).Nodup := List.nodup_cons.mpr ⟨fun h => hn (List.mem_reverse.mp h), hrev.2.1⟩
    have hch : (w :: P.reverse).IsChain F.Adj :=
      List.IsChain.cons_of_ne_nil hrev_ne hrev.2.2 (by rw [hhd]; exact hadj)
    have hlen := hP_max (w :: P.reverse) ⟨⟨by simp, hnd, hch⟩, fun _ _ => Finset.mem_univ _⟩
    simp at hlen
  let T₁ : Finset (Fin P.length) := Finset.univ.filter (fun i => 0 < i.1 ∧ F.Adj (P[0]'hP_pos) P[i.1])
  let T₂ : Finset (Fin P.length) :=
    Finset.univ.filter (fun i => i.1 + 1 < P.length ∧ F.Adj (P[P.length - 1]'(Nat.sub_lt hP_pos Nat.one_pos)) P[i.1])
  let S₁ : Finset ℕ := T₁.image Fin.val
  let S₂ : Finset ℕ := T₂.image Fin.val
  have hinjP : Function.Injective (fun i : Fin P.length => P[i.1]) := fun i j h =>
    Fin.ext ((hP.2.1.getElem_inj_iff).mp h)
  have hS₁_card : S₁.card = F.degree (P[0]'hP_pos) := by
    have h1 : S₁.card = T₁.card := Finset.card_image_of_injective T₁ Fin.val_injective
    have himg : T₁.image (fun i : Fin P.length => P[i.1]) = F.neighborFinset (P[0]'hP_pos) := by
      ext w
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, F.mem_neighborFinset, T₁]
      constructor
      · rintro ⟨i, ⟨_, hadj⟩, rfl⟩; exact hadj
      · intro hw
        rcases List.mem_iff_getElem.mp (hnbr0 w ((F.mem_neighborFinset _ _).mpr hw)) with ⟨k, hk, hkw⟩
        have hk0 : 0 < k := by
          by_contra h0; have : k = 0 := by omega
          subst this; rw [hkw] at hw; exact hw.ne rfl
        exact ⟨⟨k, hk⟩, ⟨hk0, hkw ▸ hw⟩, hkw⟩
    rw [h1, ← F.card_neighborFinset_eq_degree, ← himg, Finset.card_image_of_injective _ hinjP]
  have hS₂_card : S₂.card = F.degree (P[P.length - 1]'(Nat.sub_lt hP_pos Nat.one_pos)) := by
    have h1 : S₂.card = T₂.card := Finset.card_image_of_injective T₂ Fin.val_injective
    have himg : T₂.image (fun i : Fin P.length => P[i.1]) =
        F.neighborFinset (P[P.length - 1]'(Nat.sub_lt hP_pos Nat.one_pos)) := by
      ext w
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, F.mem_neighborFinset, T₂]
      constructor
      · rintro ⟨i, ⟨_, hadj⟩, rfl⟩; exact hadj
      · intro hw
        rcases List.mem_iff_getElem.mp (hnbrE w ((F.mem_neighborFinset _ _).mpr hw)) with ⟨k, hk, hkw⟩
        have hkE : k + 1 < P.length := by
          by_contra hge; have : k = P.length - 1 := by omega
          subst this; rw [hkw] at hw; exact hw.ne rfl
        exact ⟨⟨k, hk⟩, ⟨hkE, hkw ▸ hw⟩, hkw⟩
    rw [h1, ← F.card_neighborFinset_eq_degree, ← himg, Finset.card_image_of_injective _ hinjP]
  have hS₁_sub : ∀ i ∈ S₁, 1 ≤ i ∧ i < P.length := fun i hi => by
    rcases Finset.mem_image.mp hi with ⟨⟨k, hk⟩, hkT, rfl⟩
    exact ⟨(Finset.mem_filter.mp hkT).2.1, hk⟩
  have hS₁_adj : ∀ i (hi : i ∈ S₁), F.Adj (P[0]'hP_pos) (P[i]'(hS₁_sub i hi).2) := fun i hi => by
    rcases Finset.mem_image.mp hi with ⟨⟨k, hk⟩, hkT, rfl⟩
    exact (Finset.mem_filter.mp hkT).2.2
  have hS₂_sub : ∀ j ∈ S₂, j + 1 < P.length := fun j hj => by
    rcases Finset.mem_image.mp hj with ⟨⟨k, hk⟩, hkT, rfl⟩
    exact (Finset.mem_filter.mp hkT).2.1
  have hS₂_adj : ∀ j (hj : j ∈ S₂),
      F.Adj (P[P.length - 1]'(Nat.sub_lt hP_pos Nat.one_pos)) (P[j]'(Nat.lt_of_succ_lt (hS₂_sub j hj))) :=
    fun j hj => by
      rcases Finset.mem_image.mp hj with ⟨⟨k, hk⟩, hkT, rfl⟩
      exact (Finset.mem_filter.mp hkT).2.2
  have hS₁_ge : s ≤ S₁.card := hS₁_card ▸ hdeg _
  have hS₂_ge : s ≤ S₂.card := hS₂_card ▸ hdeg _
  have hlen3 : 3 ≤ P.length := by
    have hsub : S₁ ⊆ Finset.Ico 1 P.length := fun i hi => Finset.mem_Ico.mpr (hS₁_sub i hi)
    have hc := Finset.card_le_card hsub; rw [Nat.card_Ico] at hc; omega
  obtain ⟨L, hL, hL_ge⟩ := two_connected_path_endpoint_cycle h2 hP hlen3 hS₁_sub hS₁_adj hS₂_sub hS₂_adj
  obtain ⟨u, p, hp, hplen⟩ := listToCycle hL
  refine ⟨u, p, hp, ?_⟩
  rw [hplen]
  by_cases h2s : 2 * s ≤ L.length
  · exact (min_le_right _ _).trans h2s
  · have hP_le_L : P.length ≤ L.length := by
      rcases le_total P.length (S₁.card + S₂.card) with hle | hlt
      · rwa [min_eq_left hle] at hL_ge
      · rw [min_eq_right hlt] at hL_ge; omega
    have hL_le_P : L.length ≤ P.length :=
      hP_max L ⟨⟨by have := hL.1; omega, hL.2.1, hL.2.2.1⟩, fun _ _ => Finset.mem_univ _⟩
    have hLeqP : L.length = P.length := le_antisymm hL_le_P hP_le_L
    have hLn : Fintype.card W ≤ L.length := by
      by_contra hlt
      have hsub_lt : L.toFinset.card < (Finset.univ : Finset W).card :=
        lt_of_le_of_lt L.toFinset_card_le (by simpa using Nat.lt_of_not_le hlt)
      obtain ⟨w, _, hwL⟩ := Finset.exists_mem_notMem_of_card_lt_card hsub_lt
      have hwL' : w ∉ L := fun h => hwL (List.mem_toFinset.mpr h)
      have hL_pos : 0 < L.length := by omega
      obtain ⟨q⟩ := h2.2.1.preconnected w (L[0]'hL_pos)
      let M := q.bypass.support
      have hM_ne : M ≠ [] := SimpleGraph.Walk.support_ne_nil _
      have hM_len : 0 < M.length := List.length_pos_of_ne_nil hM_ne
      have hM0 : M[0]'hM_len = w := by rw [← List.head_eq_getElem_zero hM_ne]; exact SimpleGraph.Walk.head_support _
      have hME : M[M.length - 1]'(Nat.sub_lt hM_len Nat.one_pos) = L[0]'hL_pos := by
        rw [← List.getLast_eq_getElem hM_ne]; exact SimpleGraph.Walk.getLast_support _
      let Hits := (Finset.range M.length).filter (fun i => ∃ h : i < M.length, M[i] ∈ L)
      have hHits_ne : Hits.Nonempty := ⟨M.length - 1, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.sub_lt hM_len Nat.one_pos), _, hME ▸ List.getElem_mem hL_pos⟩⟩
      let m := Hits.min' hHits_ne
      have hm_mem := Finset.mem_filter.mp (Finset.min'_mem Hits hHits_ne)
      have hm_lt : m < M.length := Finset.mem_range.mp hm_mem.1
      have hm_L : M[m]'hm_lt ∈ L := hm_mem.2.2
      have hm_pos : 0 < m := by
        by_contra h0; have hm0 : m = 0 := by omega
        have heq : M[m]'hm_lt = w := by rw [← hM0]; congr 1
        exact hwL' (heq ▸ hm_L)
      have hm1_nL : M[m - 1]'(by omega) ∉ L := fun h => by
        have hle := Finset.min'_le Hits (m - 1) (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by omega, h⟩)
        omega
      have hadj : F.Adj (M[m - 1]'(by omega)) (M[m]'hm_lt) := by
        have hlt_q : m - 1 + 1 < q.bypass.support.length := by dsimp only [M] at hm_lt; omega
        have h1 := List.isChain_iff_getElem.mp (walk_support_isChain q.bypass) (m - 1) hlt_q
        have hpeq : M[m - 1 + 1]'(by omega) = M[m]'hm_lt := by congr 1; omega
        exact hpeq ▸ h1
      rcases List.mem_iff_getElem.mp hm_L with ⟨i₀, hi₀, hi₀_eq⟩
      let Cseg := cycSlice hL_pos (cycleVert L) i₀ L.length
      have hC_len : Cseg.length = L.length := cycSlice_length hL_pos _ _ _
      have hC_nd : Cseg.Nodup := cycSlice_nodup hL_pos (cycleVert L) (cycleVert_injective hL) i₀ _ le_rfl
      have hC_ch : Cseg.IsChain F.Adj :=
        cycSlice_isChain hL_pos (cycleVert L) (cycleVert_adj_succ hL) i₀ _
      have hC_nmem : M[m - 1]'(by omega) ∉ Cseg := fun h => by
        rw [mem_cycSlice] at h
        rcases h with ⟨t, _, heq⟩
        exact hm1_nL (heq ▸ List.getElem_mem _)
      have hC_hd : Cseg.head (List.ne_nil_of_length_pos (by omega)) = M[m]'hm_lt := by
        rw [List.head_eq_getElem_zero]
        simp only [Cseg, cycSlice, List.getElem_map, List.getElem_range, cycleVert, Nat.add_zero,
          Nat.mod_eq_of_lt hi₀, hi₀_eq]
      have hQ_nd : (M[m - 1]'(by omega) :: Cseg).Nodup := List.nodup_cons.mpr ⟨hC_nmem, hC_nd⟩
      have hQ_ch : (M[m - 1]'(by omega) :: Cseg).IsChain F.Adj :=
        List.IsChain.cons_of_ne_nil (List.ne_nil_of_length_pos (by omega)) hC_ch (hC_hd ▸ hadj)
      have hlen_ext := hP_max (M[m - 1]'(by omega) :: Cseg)
        ⟨⟨by simp, hQ_nd, hQ_ch⟩, fun _ _ => Finset.mem_univ _⟩
      simp only [List.length_cons, hC_len] at hlen_ext
      omega
    exact (min_le_left _ _).trans hLn

end

end KGLow
