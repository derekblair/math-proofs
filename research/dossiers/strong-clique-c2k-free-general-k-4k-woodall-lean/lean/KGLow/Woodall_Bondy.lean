module

public import KGLow.Woodall_BondyPred

/-!
  #1c `KGLow.Woodall_Bondy`: Step 2 and full proof of Bondy (1971) Hamiltonian pancyclicity
  (Lemma W1 of `PROOF_R1.md` §2.2).
-/

namespace KGLow

open SimpleGraph

@[expose] public section

private lemma bondy_case2b {W : Type*} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) [DecidableRel F.Adj]
    {m n ℓ : ℕ} (hm3 : 3 ≤ m) (hn : n = m + 1) (hcard : Fintype.card W = n)
    (v : Fin m → W) (hv : Function.Injective v)
    (hadj_cyc : ∀ i : Fin m, F.Adj (v i) (v (succFin m (by omega) i)))
    (w : W) (hw : ∀ i : Fin m, v i ≠ w)
    (hdeg : n / 2 + 1 ≤ F.degree w)
    (hℓ3 : 3 ≤ ℓ) (hℓ_hi : ℓ ≤ m) :
    ∃ L : List W, IsCycleList F L ∧ L.length = ℓ := by
  have hm_pos : 0 < m := by omega
  let S := Finset.univ.filter fun i : Fin m => F.Adj w (v i)
  have hS_eq : S.image v = F.neighborFinset w := by
    have hsub_img : Finset.univ.image v = Finset.univ.erase w := by
      have hsub : Finset.univ.image v ⊆ Finset.univ.erase w := by
        intro y hy
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_erase.mpr ⟨hw i, Finset.mem_univ _⟩
      have hcard1 : (Finset.univ.image v).card = m := by
        rw [Finset.card_image_of_injective _ hv, Finset.card_fin]
      have hcard2 : (Finset.univ.erase w).card = m := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, hcard]; omega
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    ext x
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      F.mem_neighborFinset]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hwx
      have hx_ne : x ∈ Finset.univ.erase w := Finset.mem_erase.mpr ⟨hwx.ne.symm, Finset.mem_univ _⟩
      rw [← hsub_img, Finset.mem_image] at hx_ne
      obtain ⟨i, _, rfl⟩ := hx_ne
      exact ⟨i, hwx, rfl⟩
  have hS_ge : F.degree w ≤ S.card := by
    rw [← F.card_neighborFinset_eq_degree, ← hS_eq, Finset.card_image_of_injective _ hv]
  let r := ℓ - 2
  have hr_bounds : 1 ≤ r ∧ r ≤ m - 2 := by omega
  let shift : Fin m → Fin m := fun i => ⟨(i.1 + r) % m, Nat.mod_lt _ hm_pos⟩
  have hshift_inj : Function.Injective shift := by
    intro a b h
    have hfin := congrArg Fin.val h
    dsimp [shift] at hfin
    rw [Nat.add_comm a.1 r, Nat.add_comm b.1 r] at hfin
    exact Fin.ext (mod_add_inj_of_lt a.2 b.2 hfin)
  have hnot_disj : ¬ Disjoint S (S.image shift) := by
    intro hdisj
    have hle := Finset.card_le_univ (S ∪ S.image shift)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hshift_inj,
      Fintype.card_fin] at hle
    omega
  rw [Finset.not_disjoint_iff] at hnot_disj
  obtain ⟨j, hjS, hj_img⟩ := hnot_disj
  obtain ⟨i, hiS, hij⟩ := Finset.mem_image.mp hj_img
  have hadj1 : F.Adj w (v i) := (Finset.mem_filter.mp hiS).2
  have hadj2 : F.Adj w (v j) := (Finset.mem_filter.mp hjS).2
  let slice := cycSlice hm_pos v i.1 (r + 1)
  have hslice_len : slice.length = r + 1 := cycSlice_length hm_pos v _ _
  have hslice_ne : slice ≠ [] := by intro h; simp [h] at hslice_len
  let L := w :: slice
  have hL_len : L.length = ℓ := by simp only [L, List.length_cons, hslice_len]; omega
  have hL_nd : L.Nodup := List.nodup_cons.mpr ⟨fun hmem => by
    rw [mem_cycSlice] at hmem
    obtain ⟨t, _, ht⟩ := hmem
    exact hw _ ht, cycSlice_nodup hm_pos v hv _ _ (by omega)⟩
  have hL_ch : L.IsChain F.Adj := by
    refine List.isChain_cons.mpr ⟨?_, cycSlice_isChain hm_pos v hadj_cyc _ _⟩
    intro b hb
    rw [List.head?_eq_some_head hslice_ne, Option.mem_some_iff] at hb
    have hh : slice.head hslice_ne = v i := by
      have := cycSlice_head hm_pos v i.1 r hslice_ne
      simpa [Nat.mod_eq_of_lt i.2] using this
    rw [← hb, hh]
    exact hadj1
  have hL_ne : L ≠ [] := List.cons_ne_nil w slice
  have hclose : F.Adj (L.getLast hL_ne) (L.head hL_ne) := by
    have hgl : L.getLast hL_ne = slice.getLast hslice_ne := List.getLast_cons hslice_ne
    have hh : L.head hL_ne = w := rfl
    rw [hgl, hh]
    have hl : slice.getLast hslice_ne = v j := by
      have := cycSlice_getLast hm_pos v i.1 r hslice_ne
      simpa [← hij] using this
    rw [hl]
    exact hadj2.symm
  exact ⟨L, ⟨by omega, hL_nd, hL_ch, fun _ => hclose⟩, hL_len⟩

/-- **Lemma W1 (Bondy 1971 Hamiltonian Pancyclicity):**
    Every Hamiltonian finite graph on `n ≥ 3` vertices with `|E(F)| > ⌊n^2 / 4⌋`
    contains simple cycles of every length `3 ≤ ℓ ≤ n`. -/
theorem bondy_pancyclic_of_hamiltonian
    {W : Type*} [Fintype W] [DecidableEq W] (F : SimpleGraph W) [DecidableRel F.Adj]
    (hn : 3 ≤ Fintype.card W)
    (hham : ∃ (u : W) (p : F.Walk u u), p.IsCycle ∧ p.length = Fintype.card W)
    (he : Fintype.card W * Fintype.card W / 4 < F.edgeFinset.card)
    {ℓ : ℕ} (hℓ3 : 3 ≤ ℓ) (hℓ_hi : ℓ ≤ Fintype.card W) :
    ∃ (u : W) (p : F.Walk u u), p.IsCycle ∧ p.length = ℓ := by
  let P : ℕ → Prop := fun n =>
    ∀ {W' : Type _} [Fintype W'] [DecidableEq W'] (F' : SimpleGraph W') [DecidableRel F'.Adj],
      Fintype.card W' = n → 3 ≤ n →
      (∃ (u : W') (p : F'.Walk u u), p.IsCycle ∧ p.length = n) →
      n * n / 4 < F'.edgeFinset.card →
      ∀ {ℓ' : ℕ}, 3 ≤ ℓ' → ℓ' ≤ n →
      ∃ (u : W') (p : F'.Walk u u), p.IsCycle ∧ p.length = ℓ'
  have hP : ∀ n, P n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro W' _ _ F' _ hn_eq hn3 hham' he' ℓ' hℓ3' hℓ_hi'
      by_cases hℓn : ℓ' = n
      · subst hℓn; exact hham'
      · have hn4 : 4 ≤ n := by omega
        obtain ⟨u0, p0, hp0, hp0_len⟩ := hham'
        obtain ⟨L0, hL0, hL0_len⟩ := cycleToList hp0
        have hL0_len' : L0.length = n := hL0_len.trans hp0_len
        have hn_pos : 0 < n := by omega
        let e0_fin : Fin L0.length ≃ W' := Equiv.ofBijective (cycleVert L0) (by
          rw [Fintype.bijective_iff_injective_and_card]
          exact ⟨cycleVert_injective hL0, by rw [Fintype.card_fin, hL0_len', hn_eq]⟩)
        let e0 : Fin n ≃ W' := (Fin.castOrderIso hL0_len'.symm).toEquiv.trans e0_fin
        have hadj0 : ∀ i : Fin n, F'.Adj (e0 i) (e0 (succFin n hn_pos i)) := fun i => by
          have hcast : ((Fin.castOrderIso hL0_len'.symm).toEquiv (succFin n hn_pos i)) =
              succFin L0.length (by omega) ((Fin.castOrderIso hL0_len'.symm).toEquiv i) := by
            apply Fin.ext; dsimp [succFin]; simp [hL0_len']
          change F'.Adj (cycleVert L0 _) (cycleVert L0 _)
          rw [hcast]
          exact cycleVert_adj_succ hL0 _
        obtain ⟨L', hL', hL'_len⟩ := bondy_pred_cycle F' hn4 hn_eq.symm e0 hadj0 he'
        have hm3 : 3 ≤ n - 1 := by omega
        let v' : Fin (n - 1) → W' := fun i => cycleVert L' ⟨i.1, by omega⟩
        have hv'_inj : Function.Injective v' := fun i j hij =>
          Fin.ext (congrArg (Fin.val : Fin L'.length → ℕ) (cycleVert_injective hL' hij))
        have hw_ex : ∃ w : W', ∀ i : Fin (n - 1), v' i ≠ w := by
          by_contra hnone
          have hsurj : Function.Surjective v' := fun w => by
            by_contra hw; exact hnone ⟨w, fun i h => hw ⟨i, h⟩⟩
          have hcard_le := Fintype.card_le_of_surjective v' hsurj
          rw [Fintype.card_fin, hn_eq] at hcard_le; omega
        obtain ⟨w, hw⟩ := hw_ex
        by_cases hdeg : F'.degree w ≤ n / 2
        · let S : Set W' := {x : W' | x ≠ w}
          let F'' := F'.induce S
          have hcard'' : Fintype.card S = n - 1 := by
            have h1 : Fintype.card {x : W' // x = w} = 1 := Fintype.card_unique
            change Fintype.card {x : W' // ¬ x = w} = n - 1
            rw [Fintype.card_subtype_compl, h1, hn_eq]
          have he'' : (n - 1) * (n - 1) / 4 < F''.edgeFinset.card := by
            have hdel := card_edgeFinset_induce_ne F' w
            have hsub := floor_sq_div_four_sub_half n
            have hsq : 2 * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
            change (n - 1) * (n - 1) / 4 < (F'.induce {x : W' | x ≠ w}).edgeFinset.card
            omega
          let L'' : List S := L'.attach.map (fun x => ⟨x.1, fun h => by
            obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp x.2
            exact hw ⟨idx, by omega⟩ (hidx_eq.trans h)⟩)
          have hL''_len : L''.length = n - 1 := by
            dsimp [L'']; rw [List.length_map, List.length_attach, hL'_len]
          have hL''_map : L''.map Subtype.val = L' := by
            dsimp [L'']; rw [List.map_map]; simp
          have hL'' : IsCycleList F'' L'' := by
            refine ⟨by omega, ?_, ?_, ?_⟩
            · exact (List.nodup_map_iff Subtype.val_injective).mp (hL''_map ▸ hL'.2.1)
            · rw [List.isChain_iff_getElem]
              intro i hi
              have hch := List.isChain_iff_getElem.mp hL'.2.2.1 i (by omega)
              change F'.Adj (L''[i]'(by omega)).1 (L''[i + 1]'(by omega)).1
              simpa [L''] using hch
            · intro hne
              have hne' : L' ≠ [] := fun h => hne (by simp [L'', h])
              have hne_map : L''.map Subtype.val ≠ [] := hL''_map ▸ hne'
              have hgl : (L''.getLast hne).1 = L'.getLast hne' := by
                have h1 : (L''.map Subtype.val).getLast hne_map = (L''.getLast hne).1 :=
                  List.getLast_map hne_map
                rw [← h1]
                simp [hL''_map]
              have hhd : (L''.head hne).1 = L'.head hne' := by
                have h1 : (L''.map Subtype.val).head hne_map = (L''.head hne).1 :=
                  List.head_map hne_map
                rw [← h1]
                simp [hL''_map]
              change F'.Adj (L''.getLast hne).1 (L''.head hne).1
              rw [hgl, hhd]; exact hL'.2.2.2 hne'
          obtain ⟨u'', p'', hp'', hp''_len⟩ := listToCycle hL''
          obtain ⟨u', p', hp', hp'_len⟩ := ih (n - 1) (by omega) F'' hcard'' hm3
            ⟨u'', p'', hp'', hp''_len.trans hL''_len⟩ he'' hℓ3' (by omega)
          exact ⟨(SimpleGraph.Embedding.induce S).toHom u',
            p'.map (SimpleGraph.Embedding.induce S).toHom,
            hp'.map Subtype.val_injective,
            (Walk.length_map _ p').trans hp'_len⟩
        · have hadj' : ∀ i : Fin (n - 1), F'.Adj (v' i) (v' (succFin (n - 1) (by omega) i)) := by
            intro i
            have hcast := cycleVert_adj_succ hL' ⟨i.1, by omega⟩
            have hs : (succFin L'.length (by omega) ⟨i.1, by omega⟩).1 =
                (succFin (n - 1) (by omega) i).1 := by
              dsimp [succFin]; simp [hL'_len]
            simpa [v', cycleVert, hs] using hcast
          obtain ⟨L_out, hL_out, hL_out_len⟩ := bondy_case2b F' hm3 (by omega) hn_eq v' hv'_inj
            hadj' w hw (by omega) hℓ3' (by omega)
          obtain ⟨u, p, hp, hplen⟩ := listToCycle hL_out
          exact ⟨u, p, hp, hplen.trans hL_out_len⟩
  exact hP (Fintype.card W) F rfl hn hham he hℓ3 hℓ_hi

end

end KGLow
