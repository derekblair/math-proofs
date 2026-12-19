module

public import KGLow.Woodall_ExtDeg

/-!
  #2c `KGLow.Woodall_WeakPancyclic`: Corollary W3 (`pancyclic_le_cycle_of_edges_gt`) of
  `PROOF_R1.md` §2.4, cleanly isolated under ≤ 100 LOC.
-/

namespace KGLow

open SimpleGraph

@[expose] public section

/-- **Corollary W3 (Weak Pancyclicity Below the Circumference):**
    If `|E(F)| > ⌊n^2 / 4⌋` (`n ≥ 3`) and `F` contains a cycle of length `c0`, then `F`
    contains simple cycles of every length `3 ≤ ℓ ≤ c0`. -/
theorem pancyclic_le_cycle_of_edges_gt
    {W : Type*} [Fintype W] [DecidableEq W] (F : SimpleGraph W) [DecidableRel F.Adj]
    (hn : 3 ≤ Fintype.card W)
    (he : Fintype.card W * Fintype.card W / 4 < F.edgeFinset.card)
    {c0 : ℕ} (hcyc : ∃ (u : W) (p : F.Walk u u), p.IsCycle ∧ p.length = c0)
    {ℓ : ℕ} (hℓ3 : 3 ≤ ℓ) (hℓ_hi : ℓ ≤ c0) :
    ∃ (u : W) (p : F.Walk u u), p.IsCycle ∧ p.length = ℓ := by
  let P : ℕ → Prop := fun n =>
    ∀ {W' : Type _} [Fintype W'] [DecidableEq W'] (F' : SimpleGraph W') [DecidableRel F'.Adj],
      Fintype.card W' = n → 3 ≤ n → n * n / 4 < F'.edgeFinset.card →
      ∀ {c' ℓ' : ℕ}, (∃ (u : W') (p : F'.Walk u u), p.IsCycle ∧ p.length = c') →
      3 ≤ ℓ' → ℓ' ≤ c' → ∃ (u : W') (p : F'.Walk u u), p.IsCycle ∧ p.length = ℓ'
  have hP : ∀ n, P n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro W' _ _ F' _ hn_eq hn3 he' c' ℓ' hcyc' hℓ3' hℓ_hi'
      obtain ⟨u0, p0, hp0, hp0_len⟩ := hcyc'
      obtain ⟨L0, hL0, hL0_len⟩ := cycleToList hp0
      obtain ⟨C, hC, hmaxC⟩ := exists_longest_cycleList F' ⟨L0, hL0⟩
      have hC_ge : c' ≤ C.length := by
        have := hmaxC L0 hL0; omega
      have hC_le : C.length ≤ n := by
        simpa [← hn_eq, List.toFinset_card_of_nodup hC.2.1] using Finset.card_le_univ C.toFinset
      by_cases hCn : C.length = n
      · obtain ⟨uh, ph, hph, hph_len⟩ := listToCycle hC
        exact bondy_pancyclic_of_hamiltonian F' (by omega)
          ⟨uh, ph, hph, hph_len.trans (hCn.trans hn_eq.symm)⟩ (hn_eq ▸ he') hℓ3' (by omega)
      · have hC_lt : C.length < Fintype.card W' := by omega
        obtain ⟨x, hxC, hxdeg⟩ := exists_deg_le_half_outside_longest_cycle F' hC hmaxC hC_lt
        let S : Set W' := {y : W' | y ≠ x}
        let F'' := F'.induce S
        have hn4 : 4 ≤ n := by have := hC.1; omega
        have hcard'' : Fintype.card S = n - 1 := by
          have h1 : Fintype.card {y : W' // y = x} = 1 := Fintype.card_unique
          change Fintype.card {y : W' // ¬ y = x} = n - 1
          rw [Fintype.card_subtype_compl, h1, hn_eq]
        have he'' : (n - 1) * (n - 1) / 4 < F''.edgeFinset.card := by
          have hdel := card_edgeFinset_induce_ne F' x
          have hsub := floor_sq_div_four_sub_half n
          have hsq : 2 * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
          change (n - 1) * (n - 1) / 4 < (F'.induce {y : W' | y ≠ x}).edgeFinset.card
          omega
        let C'' : List S := C.attach.map (fun z => ⟨z.1, fun h => hxC (h ▸ z.2)⟩)
        have hC''_map : C''.map Subtype.val = C := by dsimp [C'']; rw [List.map_map]; simp
        have hC'' : IsCycleList F'' C'' := by
          refine ⟨by dsimp [C'']; simp; exact hC.1,
            (List.nodup_map_iff Subtype.val_injective).mp (hC''_map ▸ hC.2.1), ?_, ?_⟩
          · rw [List.isChain_iff_getElem]
            intro i hi
            have hi' : i + 1 < C.length := by simpa [C''] using hi
            have hch := List.isChain_iff_getElem.mp hC.2.2.1 i hi'
            change F'.Adj (C''[i]'(by omega)).1 (C''[i + 1]'(by omega)).1
            simpa [C''] using hch
          · intro hne
            have hne' : C ≠ [] := fun h => hne (by simp [C'', h])
            have hne_map : C''.map Subtype.val ≠ [] := hC''_map ▸ hne'
            have hgl : (C''.getLast hne).1 = C.getLast hne' := by
              have h1 : (C''.map Subtype.val).getLast hne_map = (C''.getLast hne).1 :=
                List.getLast_map hne_map
              rw [← h1]; simp [hC''_map]
            have hhd : (C''.head hne).1 = C.head hne' := by
              have h1 : (C''.map Subtype.val).head hne_map = (C''.head hne).1 :=
                List.head_map hne_map
              rw [← h1]; simp [hC''_map]
            change F'.Adj (C''.getLast hne).1 (C''.head hne).1
            rw [hgl, hhd]; exact hC.2.2.2 hne'
        obtain ⟨u'', p'', hp'', hp''_len⟩ := listToCycle hC''
        have hC''_len : C''.length = C.length := by dsimp [C'']; simp
        obtain ⟨u', p', hp', hp'_len⟩ := ih (n - 1) (by omega) F'' hcard'' (by omega) he''
          ⟨u'', p'', hp'', hp''_len.trans hC''_len⟩ hℓ3' (by omega)
        exact ⟨(SimpleGraph.Embedding.induce S).toHom u',
          p'.map (SimpleGraph.Embedding.induce S).toHom,
          hp'.map Subtype.val_injective, (Walk.length_map _ p').trans hp'_len⟩
  exact hP (Fintype.card W) F rfl hn he hcyc hℓ3 hℓ_hi

end

end KGLow