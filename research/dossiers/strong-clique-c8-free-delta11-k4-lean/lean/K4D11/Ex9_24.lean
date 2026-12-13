module

public import K4D11.HC7Fin
public import K4D12.Ex9_27
public import K4D12.Cell43

/-!
  `K4D11.Ex9_24`: **HC7-3**, the **8-vertex lemma** and **Lemma B** of `PROOF_K4D11.md` §4:
  `K7` minus `≤ 3` edges is Hamilton-connected (`hc7`, transported from `hc7_fin7`); a `C₈`-free
  graph on 8 vertices has `≤ 22` edges (`l8_23`); a `C₈`-free graph on 9 vertices with `≥ 24` edges
  has exactly 24 edges and contains a `K₇` (`lemmaB`). Native, Neon review pending.
-/

namespace K4D11

open SimpleGraph KGen KGLow K4D12

-- keep lint logs (which embed the absolute source path) out of the .olean, so cold replay is byte-identical
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

@[expose] public section

set_option linter.unusedSectionVars false

/-- **HC7-3.** A graph on 7 vertices with `≥ 18` edges is Hamilton-connected. -/
theorem hc7 {W : Type*} [Fintype W] [DecidableEq W] (J : SimpleGraph W) [DecidableRel J.Adj]
    (hn : Fintype.card W = 7) (hE : 18 ≤ J.edgeFinset.card) {a b : W} (hab : a ≠ b) :
    ∃ P : List W, P.length = 7 ∧ P.Nodup ∧ P.IsChain J.Adj ∧
      P.head? = some a ∧ P.getLast? = some b := by
  obtain ⟨e1, h1a, -⟩ := equiv_step (Fintype.equivFinOfCardEq hn) a 0
  obtain ⟨e, heb, h2⟩ := equiv_step e1 b 1
  have hea : e a = 0 := by rw [h2 a (by rw [h1a]; decide) (fun h => hab (e1.injective h)), h1a]
  have hsa : e.symm 0 = a := by rw [← hea]; simp
  have hsb : e.symm 1 = b := by rw [← heb]; simp
  obtain ⟨P, hlen, hnd, hch, hhd, hlast⟩ := hc7_fin7 (pull J e) (by rw [pull_card]; exact hE)
  obtain ⟨h1, h2, h3, h4, h5⟩ := pull_path J e hlen hnd hch hhd hlast
  exact ⟨P.map e.symm, h1, h2, h3, hsa ▸ h4, hsb ▸ h5⟩

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Degree in an induced subgraph on a finset. -/
lemma degree_induce_finset (F : SimpleGraph X) [DecidableRel F.Adj] (S : Finset X) (v : (S : Set X)) :
    (F.induce (S : Set X)).degree v = (F.neighborFinset v.1 ∩ S).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext w
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coe_subtype,
    Finset.mem_inter]
  constructor
  · rintro ⟨w', hw', rfl⟩; exact ⟨hw', w'.2⟩
  · rintro ⟨hw, hwS⟩; exact ⟨⟨w, hwS⟩, hw, rfl⟩

/-- Edge count of `F[S]` as a filter of `E(F)`. -/
abbrev eS (F : SimpleGraph X) [DecidableRel F.Adj] (S : Finset X) : ℕ :=
  (F.edgeFinset.filter fun e => e.toFinset ⊆ S).card

lemma eS_eq (F : SimpleGraph X) [DecidableRel F.Adj] (S : Finset X) :
    (F.induce (S : Set X)).edgeFinset.card = eS F S := by
  rw [eS, SimpleGraph.card_filter_edgeFinset_toFinset_subset]

lemma eS_univ (F : SimpleGraph X) [DecidableRel F.Adj] : eS F Finset.univ = F.edgeFinset.card := by
  rw [eS, Finset.filter_true_of_mem (fun e _ => Finset.subset_univ _)]

/-- Removing a vertex `v ∈ S` removes exactly `|N(v) ∩ S|` edges. -/
lemma eS_erase (F : SimpleGraph X) [DecidableRel F.Adj] (S : Finset X) {v : X} (hv : v ∈ S) :
    eS F S = eS F (S.erase v) + (F.neighborFinset v ∩ S).card := by
  unfold eS
  rw [← Finset.card_filter_add_card_filter_not (s := F.edgeFinset.filter fun e => e.toFinset ⊆ S)
    (p := fun e => v ∈ e), Nat.add_comm]
  congr 1
  · congr 1
    ext e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨he, hS⟩, hve⟩
      exact ⟨he, fun w hw => Finset.mem_erase.mpr
        ⟨fun h => hve (h ▸ Sym2.mem_toFinset.mp hw), hS hw⟩⟩
    · rintro ⟨he, hS⟩
      exact ⟨⟨he, hS.trans (Finset.erase_subset _ _)⟩,
        fun hve => (Finset.mem_erase.mp (hS (Sym2.mem_toFinset.mpr hve))).1 rfl⟩
  · have himg : ((F.edgeFinset.filter fun e => e.toFinset ⊆ S).filter fun e => v ∈ e) =
        (F.neighborFinset v ∩ S).image (fun y => s(v, y)) := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          Finset.mem_image, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨⟨hab, hS⟩, hva⟩
          rcases Sym2.mem_iff.mp hva with rfl | rfl
          · exact ⟨b, ⟨hab, hS (by simp)⟩, rfl⟩
          · exact ⟨a, ⟨hab.symm, hS (by simp)⟩, Sym2.eq_swap⟩
        · rintro ⟨y, ⟨hvy, hyS⟩, he⟩
          have hsub : ∀ w, (w = v ∨ w = y) → w ∈ S := by
            rintro w (rfl | rfl)
            · exact hv
            · exact hyS
          rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · subst h1 h2
            exact ⟨⟨hvy, fun w hw => hsub w (Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hw))⟩,
              Sym2.mem_mk_left _ _⟩
          · subst h1 h2
            exact ⟨⟨hvy.symm, fun w hw => hsub w (Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hw)).symm⟩,
              Sym2.mem_mk_right _ _⟩
    rw [himg, Finset.card_image_of_injective _ (fun y z h => Sym2.congr_right.mp h)]

lemma inter_univ_card (F : SimpleGraph X) [DecidableRel F.Adj] (v : X) :
    (F.neighborFinset v ∩ Finset.univ).card = F.degree v := by
  rw [Finset.inter_univ, SimpleGraph.card_neighborFinset_eq_degree]

/-- Paths in `F[S]` for a finset `S`, lifted (alias of `K4D12.path_of_induce`). -/
lemma lift_cycle (F : SimpleGraph X) (S : Finset X)
    (h : ∃ (u : (S : Set X)) (p : (F.induce (S : Set X)).Walk u u), p.IsCycle ∧ p.length = 8) :
    ∃ (u : X) (p : F.Walk u u), p.IsCycle ∧ p.length = 8 := by
  obtain ⟨u, p, hp, hl⟩ := h
  obtain ⟨u', q, hq, hql⟩ := isCycle_induce_of_subset hp
  exact ⟨u', q, hq, hql.trans hl⟩

/-- A vertex of `≤ 1` degree in a 7-vertex graph forces `≤ 16` edges. -/
lemma two_nbrs_of_17 (J : SimpleGraph X) [DecidableRel J.Adj] (hn : Fintype.card X = 7)
    (hE : 17 ≤ J.edgeFinset.card) (v : X) : ∃ x y, x ≠ y ∧ J.Adj v x ∧ J.Adj v y := by
  have hs := card_edgeFinset_induce_ne J v
  have hc := (J.induce {x : X | x ≠ v}).card_edgeFinset_le_card_choose_two
  rw [card_subtype_ne', hn] at hc
  have h15 : (7 - 1 : ℕ).choose 2 = 15 := by decide
  have hd : 1 < (J.neighborFinset v).card := by rw [J.card_neighborFinset_eq_degree]; omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hd
  exact ⟨x, y, hxy, (J.mem_neighborFinset v x).mp hx, (J.mem_neighborFinset v y).mp hy⟩

/-- **8-vertex lemma.** A graph on 8 vertices with `≥ 23` edges has a `C₈`. -/
theorem l8_23 (F : SimpleGraph X) [DecidableRel F.Adj]
    (hn : Fintype.card X = 8) (hE : 23 ≤ F.edgeFinset.card) :
    ∃ (u : X) (p : F.Walk u u), p.IsCycle ∧ p.length = 8 := by
  by_cases hd : ∀ v, 4 ≤ F.degree v
  · exact d8 F hn hd
  push Not at hd
  obtain ⟨y, hy⟩ := hd
  by_contra hC8
  let S : Finset X := Finset.univ.erase y
  have hScard : S.card = 7 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hn]
  have hsplit := eS_erase F Finset.univ (Finset.mem_univ y)
  rw [eS_univ, inter_univ_card] at hsplit
  have hsplit' : F.edgeFinset.card = eS F S + F.degree y := hsplit
  have hJ : (F.induce (S : Set X)).edgeFinset.card = eS F S := eS_eq F S
  have hcS : Fintype.card (S : Set X) = 7 := by rw [card_coe_finset, hScard]
  have hch := (F.induce (S : Set X)).card_edgeFinset_le_card_choose_two
  rw [hcS] at hch
  have h21 : (7 : ℕ).choose 2 = 21 := by decide
  have hdeg2 : 1 < (F.neighborFinset y).card := by rw [F.card_neighborFinset_eq_degree]; omega
  obtain ⟨b, hb, b', hb', hbb⟩ := Finset.one_lt_card.mp hdeg2
  have hbS : b ∈ S := Finset.mem_erase.mpr ⟨fun h => F.irrefl (h ▸ (F.mem_neighborFinset y b).mp hb), Finset.mem_univ _⟩
  have hb'S : b' ∈ S := Finset.mem_erase.mpr ⟨fun h => F.irrefl (h ▸ (F.mem_neighborFinset y b').mp hb'), Finset.mem_univ _⟩
  obtain ⟨P, h1, h2, h3, h4, h5⟩ := hc7 (F.induce (S : Set X)) hcS (by omega)
    (a := ⟨b, hbS⟩) (b := ⟨b', hb'S⟩) (fun h => hbb (congrArg Subtype.val h))
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := path_of_induce (G := F) h1 h2 h3 h4 h5
  exact c8_of_path7 (G := F) (K := S) hC8 g1 g2 g3 g4 g5 g6
    (Finset.notMem_erase y _) ((F.mem_neighborFinset y b).mp hb) ((F.mem_neighborFinset y b').mp hb')

lemma card_inter_erase_ge (F : SimpleGraph X) [DecidableRel F.Adj] (v x : X) :
    F.degree v - 1 ≤ (F.neighborFinset v ∩ Finset.univ.erase x).card := by
  rw [Finset.inter_erase, Finset.inter_univ, ← F.card_neighborFinset_eq_degree]
  exact Finset.pred_card_le_card_erase

/-- **Lemma B.** A `C₈`-free graph on 9 vertices with `≥ 24` edges has exactly 24 edges and
contains a 7-clique. -/
theorem lemmaB (F : SimpleGraph X) [DecidableRel F.Adj] (hn : Fintype.card X = 9)
    (hE : 24 ≤ F.edgeFinset.card) (hC8 : ¬ ∃ (u : X) (p : F.Walk u u), p.IsCycle ∧ p.length = 8) :
    F.edgeFinset.card = 24 ∧ ∃ K : Finset X, K.card = 7 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → F.Adj a b := by
  have hne : (Finset.univ : Finset X).Nonempty := Finset.univ_nonempty_iff.mpr
    (Fintype.card_pos_iff.mp (by omega))
  obtain ⟨x, -, hxmin⟩ := Finset.exists_min_image Finset.univ (fun v => F.degree v) hne
  let S1 : Finset X := Finset.univ.erase x
  have hS1 : S1.card = 8 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hn]
  have hc1 : Fintype.card (S1 : Set X) = 8 := by rw [card_coe_finset, hS1]
  have hsp1 := eS_erase F Finset.univ (Finset.mem_univ x)
  rw [eS_univ, inter_univ_card] at hsp1
  have hsp1' : F.edgeFinset.card = eS F S1 + F.degree x := hsp1
  have hδ4 : F.degree x ≤ 4 := by
    by_contra h
    refine hC8 (lift_cycle F S1 (d8 _ hc1 fun v => ?_))
    rw [degree_induce_finset]
    have h1 : F.degree v.1 - 1 ≤ (F.neighborFinset v.1 ∩ S1).card := card_inter_erase_ge F v.1 x
    have h2 := hxmin v.1 (Finset.mem_univ _)
    omega
  have h22 : eS F S1 ≤ 22 := by
    by_contra h
    exact hC8 (lift_cycle F S1 (l8_23 _ hc1 (by rw [eS_eq]; omega)))
  have hδ2 : 2 ≤ F.degree x := by omega
  obtain ⟨y, hyS1, hy3⟩ : ∃ y ∈ S1, (F.neighborFinset y ∩ S1).card ≤ 3 := by
    by_contra hall
    push Not at hall
    exact hC8 (lift_cycle F S1 (d8 _ hc1 fun v => by
      rw [degree_induce_finset]; have := hall v.1 v.2; omega))
  have hyx : y ≠ x := (Finset.mem_erase.mp hyS1).1
  let S : Finset X := S1.erase y
  have hScard : S.card = 7 := by rw [Finset.card_erase_of_mem hyS1, hS1]
  have hsp2 := eS_erase F S1 hyS1
  have memS : ∀ v, v ∈ S ↔ v ≠ y ∧ v ≠ x := fun v => by
    simp only [S, S1, Finset.mem_erase, Finset.mem_univ, and_true]
  have hxS : x ∉ S := fun h => ((memS x).mp h).2 rfl
  have hyS : y ∉ S := fun h => ((memS y).mp h).1 rfl
  let J := F.induce (S : Set X)
  have hcS : Fintype.card (S : Set X) = 7 := by rw [card_coe_finset, hScard]
  have hJE : J.edgeFinset.card = eS F S := eS_eq F S
  have hJ21 := J.card_edgeFinset_le_card_choose_two
  rw [hcS] at hJ21
  have h21 : (7 : ℕ).choose 2 = 21 := by decide
  -- `N(y) ∩ S1 = N(y) ∩ S` and `deg y - 1 ≤ |N(y) ∩ S1|`
  have hBeq : F.neighborFinset y ∩ S1 = F.neighborFinset y ∩ S := by
    ext v
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, S, Finset.mem_erase]
    constructor
    · rintro ⟨h, hv⟩; exact ⟨h, (F.ne_of_adj h).symm, hv⟩
    · rintro ⟨h, -, hv⟩; exact ⟨h, hv⟩
  have hBge : F.degree y - 1 ≤ (F.neighborFinset y ∩ S1).card := card_inter_erase_ge F y x
  have hsp2' : eS F S1 = eS F S + (F.neighborFinset y ∩ S1).card := hsp2
  have hBc : (F.neighborFinset y ∩ S1).card = (F.neighborFinset y ∩ S).card := by rw [hBeq]
  have hdy := hxmin y (Finset.mem_univ _)
  have hJ17 : 17 ≤ J.edgeFinset.card := by omega
  have hJδ := two_nbrs_of_17 J hcS hJ17
  have other : ∀ (v w : (S : Set X)), ∃ z, z ≠ w ∧ J.Adj v z := fun v w => by
    obtain ⟨p, q, hpq, hp, hq⟩ := hJδ v
    by_cases hpw : p = w
    · exact ⟨q, fun h => hpq (hpw.trans h.symm), hq⟩
    · exact ⟨p, hpw, hp⟩
  by_cases hxy : F.Adj x y
  · by_cases hab : ∃ a ∈ F.neighborFinset x ∩ S, ∃ b ∈ F.neighborFinset y ∩ S, a ≠ b
    · obtain ⟨a, ha, b, hb, hne⟩ := hab
      have haS := (Finset.mem_inter.mp ha).2
      have hbS := (Finset.mem_inter.mp hb).2
      obtain ⟨P, h1, h2, h3, h4, h5⟩ := lemma7A_P6 J hcS (by omega) (a := ⟨a, haS⟩) (b := ⟨b, hbS⟩)
        (fun h => hne (congrArg Subtype.val h)) (other _ _) (other _ _)
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := path_of_induce (G := F) h1 h2 h3 h4 h5
      exact absurd (c8_of_path6 (G := F) (K := S) hC8 g1 g2 g3 g4 g5 g6 hxS hyS hxy
        ((F.mem_neighborFinset x a).mp (Finset.mem_inter.mp ha).1)
        ((F.mem_neighborFinset y b).mp (Finset.mem_inter.mp hb).1)) id
    · push Not at hab
      -- `deg x ≤ |A| + 1`
      have hdx : F.degree x ≤ (F.neighborFinset x ∩ S).card + 1 := by
        have hsub : F.neighborFinset x ⊆ insert y (F.neighborFinset x ∩ S) := by
          intro v hv
          by_cases hvy : v = y
          · exact Finset.mem_insert.mpr (Or.inl hvy)
          · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_inter.mpr ⟨hv, (memS v).mpr ⟨hvy, ?_⟩⟩))
            exact ((F.mem_neighborFinset x v).mp hv).ne.symm
        rw [← F.card_neighborFinset_eq_degree]
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have hBpos : 0 < (F.neighborFinset y ∩ S).card := by omega
      have hApos : 0 < (F.neighborFinset x ∩ S).card := by omega
      obtain ⟨b0, hb0⟩ := Finset.card_pos.mp hBpos
      obtain ⟨a0, ha0⟩ := Finset.card_pos.mp hApos
      have hA1 : (F.neighborFinset x ∩ S).card ≤ 1 :=
        Finset.card_le_one.mpr fun a ha a' ha' => (hab a ha b0 hb0).trans (hab a' ha' b0 hb0).symm
      have hB1 : (F.neighborFinset y ∩ S).card ≤ 1 :=
        Finset.card_le_one.mpr fun b hb b' hb' => (hab a0 ha0 b hb).symm.trans (hab a0 ha0 b' hb')
      have hJfull : (Fintype.card (S : Set X)).choose 2 ≤ J.edgeFinset.card := by rw [hcS]; omega
      refine ⟨by omega, S, hScard, fun a ha b hb hab' => ?_⟩
      exact adj_of_full J hJfull (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (fun h => hab' (congrArg Subtype.val h))
  · have hdx : F.degree x = (F.neighborFinset x ∩ S).card := by
      rw [← F.card_neighborFinset_eq_degree]
      congr 1
      ext v
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, iff_self_and]
      intro h
      exact (memS v).mpr ⟨fun hv => hxy (hv ▸ h), (F.ne_of_adj h).symm⟩
    exfalso
    let B' : Finset (S : Set X) := Finset.univ.filter fun v => F.Adj x v.1
    have hsubA : F.neighborFinset x ∩ S ⊆ B'.map (Function.Embedding.subtype _) := fun a ha => by
      have haS := (Finset.mem_inter.mp ha).2
      refine Finset.mem_map.mpr ⟨⟨a, haS⟩, ?_, rfl⟩
      simp only [B', Finset.mem_filter, Finset.mem_univ, true_and]
      exact (F.mem_neighborFinset x a).mp (Finset.mem_inter.mp ha).1
    have hB'card := (Finset.card_le_card hsubA).trans (Finset.card_map _).le
    by_cases hA4 : 4 ≤ (F.neighborFinset x ∩ S).card
    · obtain ⟨s, hs, t, ht, hst, P, h1, h2, h3, h4, h5⟩ :=
        lemma7A_AH J hcS (by omega) hJδ B' (by omega)
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := path_of_induce (G := F) h1 h2 h3 h4 h5
      exact c8_of_path7 (G := F) (K := S) hC8 g1 g2 g3 g4 g5 g6 hxS
        (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp ht).2
    · have hJ18 : 18 ≤ J.edgeFinset.card := by omega
      have h2 : 1 < B'.card := by omega
      obtain ⟨s, hs, t, ht, hst⟩ := Finset.one_lt_card.mp h2
      obtain ⟨P, h1, h2, h3, h4, h5⟩ := hc7 J hcS hJ18 hst
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := path_of_induce (G := F) h1 h2 h3 h4 h5
      exact c8_of_path7 (G := F) (K := S) hC8 g1 g2 g3 g4 g5 g6 hxS
        (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp ht).2

end
end K4D11
