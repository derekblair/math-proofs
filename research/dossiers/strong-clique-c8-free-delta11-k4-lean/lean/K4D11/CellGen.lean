module

public import K4D12.Cell43

/-!
  `K4D11.CellGen`: the cell-`(4,3)` count of `K4D12.cell43_bound` with `|U|` and `Δ` as parameters
  and the pendant / non-pendant sub-cases kept apart (`PROOF_K4D11.md` §4, §6): a 7-set `K`
  disjoint from `U` with `≥ 16` edges of `C` gives `|C| ≤ |C avoiding U| + 7|U| + Δ`, and either
  `|C| ≤ |C avoiding U| + 7|U|` (non-pendant) or `K` carries `≤ 16` edges of `C` (pendant).
  Native, Neon review pending.
-/

namespace K4D11

open SimpleGraph KGen KGLow K4D12

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

-- keep lint logs (which embed the absolute source path) out of the .olean, so cold replay is byte-identical
set_option linter.unusedVariables false

@[expose] public section

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Pendant vertex: if `v ∈ K` (`|K| = 7`) has no two distinct `G`-neighbours in `K`, then `K`
carries `≤ 16` edges of `C`. -/
lemma cin_pendant (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (K : Finset V) (hK : K.card = 7) (v : (K : Set V))
    (hv : ∀ x y : (K : Set V), x ≠ y → (G.induce (K : Set V)).Adj v x →
      ¬ (G.induce (K : Set V)).Adj v y) :
    (C.filter fun e => ∀ v ∈ e, v ∈ K).card ≤ 16 := by
  let K' := K.erase v.1
  have hK' : K'.card = 6 := by rw [Finset.card_erase_of_mem v.2, hK]
  let A := C.filter fun e => ∀ w ∈ e, w ∈ K'
  let B := C.filter fun e => v.1 ∈ e ∧ ∀ w ∈ e, w ∈ K
  have hsub : (C.filter fun e => ∀ v ∈ e, v ∈ K) ⊆ A ∪ B := by
    intro e he
    obtain ⟨heC, hall⟩ := Finset.mem_filter.mp he
    by_cases hve : v.1 ∈ e
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heC, hve, hall⟩)
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heC, fun w hw => ?_⟩)
      exact Finset.mem_erase.mpr ⟨fun h => hve (h ▸ hw), hall w hw⟩
  have hA : A.card ≤ 15 := by
    have h1 := card_Cin_le_induce G C (fun a b h => hC.1 _ h) K'
    have h2 := (G.induce (K' : Set V)).card_edgeFinset_le_card_choose_two
    rw [card_coe_finset, hK'] at h2
    have h3 : (6 : ℕ).choose 2 = 15 := by decide
    exact h1.trans (h2.trans h3.le)
  have hB : B.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun e1 he1 e2 he2 => ?_
    obtain ⟨he1C, hv1, hall1⟩ := Finset.mem_filter.mp he1
    obtain ⟨he2C, hv2, hall2⟩ := Finset.mem_filter.mp he2
    obtain ⟨w1, rfl⟩ := Sym2.mem_iff_exists.mp hv1
    obtain ⟨w2, rfl⟩ := Sym2.mem_iff_exists.mp hv2
    have hw1 : w1 ∈ K := hall1 w1 (Sym2.mem_mk_right _ _)
    have hw2 : w2 ∈ K := hall2 w2 (Sym2.mem_mk_right _ _)
    have a1 : G.Adj v.1 w1 := hC.1 _ he1C
    have a2 : G.Adj v.1 w2 := hC.1 _ he2C
    by_cases h : w1 = w2
    · rw [h]
    · exact absurd a2 (hv ⟨w1, hw1⟩ ⟨w2, hw2⟩ (fun h' => h (congrArg Subtype.val h')) a1)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

theorem cell_gen (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C) {D : ℕ} (hdeg : ∀ x, G.degree x ≤ D)
    (U K : Finset V) (hK : K.card = 7) (hKU : Disjoint K U)
    (hCK : 16 ≤ (C.filter fun e => ∀ v ∈ e, v ∈ K).card) :
    C.card ≤ (C.filter fun e => ∀ v ∈ e, v ∉ U).card + U.card * 7 + D ∧
      (C.card ≤ (C.filter fun e => ∀ v ∈ e, v ∉ U).card + U.card * 7 ∨
        (C.filter fun e => ∀ v ∈ e, v ∈ K).card ≤ 16) := by
  let CU := C.filter fun e => ∃ v ∈ e, v ∈ U
  have hpart : CU.card + (C.filter fun e => ∀ v ∈ e, v ∉ U).card = C.card := by
    have hneg : C.filter (fun e => ¬ ∃ v ∈ e, v ∈ U) = C.filter fun e => ∀ v ∈ e, v ∉ U := by
      ext e; simp
    rw [← hneg]; exact Finset.card_filter_add_card_filter_not (s := C) (p := fun e => ∃ v ∈ e, v ∈ U)
  let CUK := CU.filter fun e => ∃ v ∈ e, v ∈ K
  let Cout := CU.filter fun e => ∀ v ∈ e, v ∉ K
  have hpart2 : CUK.card + Cout.card = CU.card := by
    have hneg : CU.filter (fun e => ¬ ∃ v ∈ e, v ∈ K) = Cout := by ext e; simp [Cout]
    rw [← hneg]; exact Finset.card_filter_add_card_filter_not (s := CU) (p := fun e => ∃ v ∈ e, v ∈ K)
  -- `|C_{UK}| ≤ 28`
  have hUK : CUK.card ≤ U.card * 7 := by
    have hsub : CUK ⊆ (U ×ˢ K).image (fun p => s(p.1, p.2)) := by
      intro e he
      obtain ⟨he1, ⟨k, hk, hkK⟩⟩ := Finset.mem_filter.mp he
      obtain ⟨_, ⟨u, hu, huU⟩⟩ := Finset.mem_filter.mp he1
      have hne : u ≠ k := fun h => Finset.disjoint_left.mp hKU hkK (h ▸ huU)
      have heq : e = s(u, k) := (Sym2.mem_and_mem_iff hne).mp ⟨hu, hk⟩
      exact Finset.mem_image.mpr ⟨(u, k), Finset.mem_product.mpr ⟨huU, hkK⟩, heq.symm⟩
    calc CUK.card ≤ ((U ×ˢ K).image (fun p => s(p.1, p.2))).card := Finset.card_le_card hsub
      _ ≤ (U ×ˢ K).card := Finset.card_image_le
      _ = U.card * 7 := by rw [Finset.card_product, hK]
  -- every outer edge is `s(y, z)` with `y, z ∉ K`
  have hout : ∀ e ∈ Cout, ∃ y z, e = s(y, z) ∧ s(y, z) ∈ C ∧ y ∉ K ∧ z ∉ K := by
    intro e he
    obtain ⟨he1, hall⟩ := Finset.mem_filter.mp he
    have heC := (Finset.mem_filter.mp he1).1
    induction e using Sym2.ind with
    | _ y z => exact ⟨y, z, rfl, heC, hall y (Sym2.mem_mk_left y z), hall z (Sym2.mem_mk_right y z)⟩
  have hout12 : Cout.card ≤ D ∧ (Cout.card = 0 ∨ (C.filter fun e => ∀ v ∈ e, v ∈ K).card ≤ 16) := by
    let J := G.induce (K : Set V)
    by_cases hNP : ∀ v : (K : Set V), ∃ x y : (K : Set V), x ≠ y ∧ J.Adj v x ∧ J.Adj v y
    · have h0 : Cout = ∅ := Finset.eq_empty_of_forall_notMem fun e he => by
        obtain ⟨y, z, -, hyz, hy, hz⟩ := hout e he
        exact no_outer_np G C hC8 hC hK hCK hNP hyz hy hz
      rw [h0, Finset.card_empty]; exact ⟨Nat.zero_le _, Or.inl rfl⟩
    · push Not at hNP
      obtain ⟨v, hv⟩ := hNP
      have hCK16 : (C.filter fun e => ∀ v ∈ e, v ∈ K).card ≤ 16 := cin_pendant G C hC K hK v hv
      refine ⟨?_, Or.inr hCK16⟩
      let H0 := (cG G C hC).induce (K : Set V)
      have hn : Fintype.card (K : Set V) = 7 := (card_coe_finset K).trans hK
      have hHE : 16 ≤ H0.edgeFinset.card :=
        le_trans hCK (card_Cin_le_induce (cG G C hC) C (fun a b h => h) K)
      have hvH : ∀ x y, x ≠ y → H0.Adj v x → ¬ H0.Adj v y := fun x y hxy hx hy =>
        hv x y hxy (hC.1 _ hx) (hC.1 _ hy)
      have hpc := pend_clique H0 hn hHE v hvH
      let K' := K.erase v.1
      have hK' : K'.card = 6 := by rw [Finset.card_erase_of_mem v.2, hK]
      have hcl : ∀ a ∈ K', ∀ b ∈ K', a ≠ b → s(a, b) ∈ C := by
        intro a ha b hb hab
        obtain ⟨hav, haK⟩ := Finset.mem_erase.mp ha
        obtain ⟨hbv, hbK⟩ := Finset.mem_erase.mp hb
        exact hpc ⟨a, haK⟩ ⟨b, hbK⟩ (fun h => hav (congrArg Subtype.val h))
          (fun h => hbv (congrArg Subtype.val h)) (fun h => hab (congrArg Subtype.val h))
      have hclG : ∀ a ∈ K', ∀ b ∈ K', a ≠ b → G.Adj a b := fun a ha b hb hab =>
        hC.1 _ (hcl a ha b hb hab)
      have hnK' : ∀ w, w ∉ K → w ∉ K' := fun w hw h => hw (Finset.mem_of_mem_erase h)
      by_cases hβ : ∃ β, β ∉ K' ∧ 5 ≤ (K'.filter (G.Adj β)).card
      · obtain ⟨β, hβK, hβ5⟩ := hβ
        have hsub : Cout ⊆ C.filter fun e => β ∈ e := by
          intro e he
          obtain ⟨y, z, rfl, hyz, hy, hz⟩ := hout e he
          refine Finset.mem_filter.mpr ⟨hyz, ?_⟩
          rcases outer_big G C hC8 hC hK' hcl hyz (hnK' y hy) (hnK' z hz) with h | h
          · by_cases hyβ : y = β
            · rw [hyβ]; exact Sym2.mem_mk_left _ _
            · exact absurd (two_big G hC8 hK' hclG hyβ (hnK' y hy) hβK h hβ5) id
          · by_cases hzβ : z = β
            · rw [hzβ]; exact Sym2.mem_mk_right _ _
            · exact absurd (two_big G hC8 hK' hclG hzβ (hnK' z hz) hβK h hβ5) id
        exact (Finset.card_le_card hsub).trans
          ((card_filter_mem_le_degree G C hC.1 β).trans (hdeg β))
      · push Not at hβ
        have h0 : Cout = ∅ := Finset.eq_empty_of_forall_notMem fun e he => by
          obtain ⟨y, z, -, hyz, hy, hz⟩ := hout e he
          rcases outer_big G C hC8 hC hK' hcl hyz (hnK' y hy) (hnK' z hz) with h | h
          · exact absurd h (Nat.not_le.mpr (hβ y (hnK' y hy)))
          · exact absurd h (Nat.not_le.mpr (hβ z (hnK' z hz)))
        rw [h0, Finset.card_empty]; omega
  rcases hout12 with ⟨h1, h2 | h2⟩
  · exact ⟨by omega, Or.inl (by omega)⟩
  · exact ⟨by omega, Or.inr h2⟩

end
end K4D11
