module

public import KGen.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Data.Set.Card

/-
  `LD3/TutteBergeEasy.lean`: Deleted-vertex graph `delGraph H U`, component partition identity
  (`PROOF_1A.md` Prop. 3.1), easy Tutte–Berge upper bound (Lemma 3.2), component edge-sum
  identity, and `delGraph_edges_zero_of_compHalfSum_zero` (`MAJOR-2` fix).
-/

namespace KGen

open scoped Classical
open SimpleGraph KGen.CCKP43M

@[expose] public section

/-- `H - U` defined identically to Mathlib's `SimpleGraph.IsTutteViolator`. -/
abbrev delGraph {V : Type*} (H : SimpleGraph V) (U : Finset V) :
    SimpleGraph ((⊤ : H.Subgraph).deleteVerts (U : Set V)).verts :=
  ((⊤ : H.Subgraph).deleteVerts (U : Set V)).coe

/-- `∑_{C ∈ comp(H - U)} ⌊|V(C)| / 2⌋`. -/
noncomputable def compHalfSum {V : Type*} [Fintype V] (H : SimpleGraph V) (U : Finset V) : ℕ :=
  ∑ c : (delGraph H U).ConnectedComponent, c.supp.ncard / 2

/-- Number of odd connected components `o(H - U)`. -/
noncomputable def oddCompCard {V : Type*} [Fintype V] (H : SimpleGraph V) (U : Finset V) : ℕ :=
  (delGraph H U).oddComponents.ncard

private noncomputable def compFinset {V : Type*} [Fintype V] (H : SimpleGraph V) (U : Finset V)
    (c : (delGraph H U).ConnectedComponent) :
    Finset ((⊤ : H.Subgraph).deleteVerts (U : Set V)).verts :=
  Finset.univ.filter fun v => (delGraph H U).connectedComponentMk v = c

private lemma coe_compFinset {V : Type*} [Fintype V] (H : SimpleGraph V) (U : Finset V)
    (c : (delGraph H U).ConnectedComponent) :
    (compFinset H U c : Set ((⊤ : H.Subgraph).deleteVerts (U : Set V)).verts) = c.supp := by
  ext v
  simp [compFinset, ConnectedComponent.mem_supp_iff]

private lemma card_compFinset_eq_ncard {V : Type*} [Fintype V] (H : SimpleGraph V) (U : Finset V)
    (c : (delGraph H U).ConnectedComponent) :
    (compFinset H U c).card = c.supp.ncard := by
  rw [← Set.ncard_coe_finset, coe_compFinset]

lemma delGraph_card_verts {V : Type*} [Fintype V] (H : SimpleGraph V) (U : Finset V) :
    Fintype.card ((⊤ : H.Subgraph).deleteVerts (U : Set V)).verts + U.card = Fintype.card V := by
  have heq :
      Fintype.card ((⊤ : H.Subgraph).deleteVerts (U : Set V)).verts =
        (Finset.univ \ U).card := by
    rw [← Fintype.card_coe (Finset.univ \ U)]
    exact Fintype.card_congr
      { toFun := fun v => ⟨v.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, v.2.2⟩⟩
        invFun := fun v => ⟨v.1, Set.mem_univ _, (Finset.mem_sdiff.mp v.2).2⟩
        left_inv := fun v => Subtype.ext rfl
        right_inv := fun v => Subtype.ext rfl }
  rw [heq, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U), Finset.card_univ]

/-- **Proposition 3.1 (`PROOF_1A.md`):** `|V| = |U| + 2 * ∑ t_C + o(H - U)`. -/
theorem card_verts_eq_tutteBerge_decomp {V : Type*} [Fintype V] (H : SimpleGraph V)
    (U : Finset V) :
    Fintype.card V = U.card + 2 * compHalfSum H U + oddCompCard H U := by
  have hfib :
      Fintype.card ((⊤ : H.Subgraph).deleteVerts (U : Set V)).verts =
        ∑ c : (delGraph H U).ConnectedComponent, c.supp.ncard := by
    rw [← Finset.card_univ]
    rw [Finset.card_eq_sum_card_fiberwise
      (f := (delGraph H U).connectedComponentMk)
      (t := (Finset.univ : Finset (delGraph H U).ConnectedComponent))
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← card_compFinset_eq_ncard H U c]
    congr 1
  have hodd :
      oddCompCard H U =
        ∑ c : (delGraph H U).ConnectedComponent, if Odd c.supp.ncard then 1 else 0 := by
    unfold oddCompCard
    have hset :
        (delGraph H U).oddComponents =
          ((Finset.univ.filter fun c : (delGraph H U).ConnectedComponent =>
            Odd c.supp.ncard) : Set (delGraph H U).ConnectedComponent) := by
      ext c
      simp [SimpleGraph.oddComponents]
    rw [hset, Set.ncard_coe_finset, Finset.card_filter]
  have hpart :
      ∑ c : (delGraph H U).ConnectedComponent, c.supp.ncard =
        2 * compHalfSum H U + oddCompCard H U := by
    rw [hodd, compHalfSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : Odd c.supp.ncard
    · rw [if_pos h]
      obtain ⟨k, hk⟩ := h
      omega
    · rw [if_neg h]
      rw [Nat.not_odd_iff_even] at h
      obtain ⟨k, hk⟩ := h
      omega
  have hcard := delGraph_card_verts H U
  omega

lemma oddCompCard_mod_two_of_even {V : Type*} [Fintype V] (H : SimpleGraph V) (U : Finset V)
    (heven : Even (Fintype.card V)) :
    oddCompCard H U % 2 = U.card % 2 := by
  have hdecomp := card_verts_eq_tutteBerge_decomp H U
  obtain ⟨k, hk⟩ := heven
  omega

/-- **Lemma 3.2 (`PROOF_1A.md`):** Easy Tutte–Berge upper bound for every matching `M` and `U ⊆ V`. -/
theorem matching_card_le_tutteBerge {V : Type*} [Fintype V] {H : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : IsMatchingSet H M) (U : Finset V) :
    M.card ≤ U.card + compHalfSum H U := by
  let M_U := M.filter fun e => ∃ u ∈ U, u ∈ e
  let M_I := M.filter fun e => ¬ ∃ u ∈ U, u ∈ e
  have hsplit : M.card = M_U.card + M_I.card := by
    simpa [M_U, M_I] using (Finset.card_filter_add_card_filter_not
      (fun e => ∃ u ∈ U, u ∈ e) (s := M)).symm
  have hMU_le : M_U.card ≤ U.card := by
    by_cases hU : U.Nonempty
    · obtain ⟨u₀, _⟩ := hU
      have hex : ∀ e ∈ M_U, ∃ u ∈ U, u ∈ e := fun e he => (Finset.mem_filter.mp he).2
      let g : Sym2 V → V := fun e =>
        if h : e ∈ M_U then (hex e h).choose else u₀
      refine Finset.card_le_card_of_injOn g ?_ ?_
      · intro e he
        have he' : e ∈ M_U := Finset.mem_coe.mp he
        dsimp [g]
        rw [dif_pos he']
        exact Finset.mem_coe.mpr (hex e he').choose_spec.1
      · intro e₁ he₁ e₂ he₂ heq
        have he₁' : e₁ ∈ M_U := Finset.mem_coe.mp he₁
        have he₂' : e₂ ∈ M_U := Finset.mem_coe.mp he₂
        dsimp [g] at heq
        rw [dif_pos he₁', dif_pos he₂'] at heq
        have he₁M : e₁ ∈ M := (Finset.mem_filter.mp he₁').1
        have he₂M : e₂ ∈ M := (Finset.mem_filter.mp he₂').1
        exact hM.2 e₁ he₁M e₂ he₂M _ (hex e₁ he₁').choose_spec.2
          (heq ▸ (hex e₂ he₂').choose_spec.2)
    · rw [Finset.not_nonempty_iff_eq_empty] at hU
      subst hU
      have h0 : M_U = ∅ := by ext e; simp [M_U]
      simp [h0]
  let Mc : (delGraph H U).ConnectedComponent → Finset (Sym2 V) := fun c =>
    M_I.filter fun e => ∀ v ∈ e,
      ∃ hv : v ∈ ((⊤ : H.Subgraph).deleteVerts (U : Set V)).verts,
        (delGraph H U).connectedComponentMk ⟨v, hv⟩ = c
  have hMI_eq : M_I = Finset.univ.biUnion Mc := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Mc, Finset.mem_filter]
    constructor
    · intro he
      obtain ⟨heM, hnoU⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with
      | _ x y =>
        have hadj : H.Adj x y := H.mem_edgeSet.mp (hM.1 _ heM)
        have hxU : x ∉ U := fun hx => hnoU ⟨x, hx, Sym2.mem_mk_left x y⟩
        have hyU : y ∉ U := fun hy => hnoU ⟨y, hy, Sym2.mem_mk_right x y⟩
        have hxW : x ∈ ((⊤ : H.Subgraph).deleteVerts (U : Set V)).verts :=
          ⟨Set.mem_univ x, hxU⟩
        have hyW : y ∈ ((⊤ : H.Subgraph).deleteVerts (U : Set V)).verts :=
          ⟨Set.mem_univ y, hyU⟩
        have hadj_del : (delGraph H U).Adj ⟨x, hxW⟩ ⟨y, hyW⟩ := by
          simp [delGraph, hxU, hyU, hadj]
        refine ⟨(delGraph H U).connectedComponentMk ⟨x, hxW⟩, he, fun v hv => ?_⟩
        rw [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl
        · exact ⟨hxW, rfl⟩
        · exact ⟨hyW, (ConnectedComponent.connectedComponentMk_eq_of_adj hadj_del).symm⟩
    · rintro ⟨_, he, _⟩
      exact he
  have hMc_disj :
      Set.PairwiseDisjoint (↑(Finset.univ : Finset (delGraph H U).ConnectedComponent)) Mc := by
    intro c₁ _ c₂ _ hne
    change Disjoint (Mc c₁) (Mc c₂)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [Mc, Finset.mem_filter] at he₁ he₂
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨hx₁, hc₁⟩ := he₁.2 x (Sym2.mem_mk_left x y)
      obtain ⟨hx₂, hc₂⟩ := he₂.2 x (Sym2.mem_mk_left x y)
      exact hne (hc₁.symm.trans hc₂)
  have hMI_card : M_I.card = ∑ c : (delGraph H U).ConnectedComponent, (Mc c).card := by
    rw [hMI_eq, Finset.card_biUnion (fun c₁ hc₁ c₂ hc₂ hne => hMc_disj hc₁ hc₂ hne)]
  have hMc_le : ∀ c : (delGraph H U).ConnectedComponent, (Mc c).card ≤ c.supp.ncard / 2 := by
    intro c
    have hMc_sub : Mc c ⊆ M := fun e he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
    have hMc_match : IsMatchingSet H (Mc c) := hM.subset hMc_sub
    have hMV : (MVerts (Mc c)).card = 2 * (Mc c).card := card_MVerts_eq_two_mul hMc_match
    have hMV_sub : MVerts (Mc c) ⊆ (compFinset H U c).image Subtype.val := by
      intro v hv
      obtain ⟨e, he, hve⟩ := mem_MVerts_iff.mp hv
      obtain ⟨hvW, hvc⟩ := (Finset.mem_filter.mp he).2 v hve
      exact Finset.mem_image.mpr
        ⟨⟨v, hvW⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvc⟩, rfl⟩
    have hle := (Finset.card_le_card hMV_sub).trans Finset.card_image_le
    rw [hMV, card_compFinset_eq_ncard H U c] at hle
    omega
  have hMI_le : M_I.card ≤ compHalfSum H U := by
    rw [hMI_card, compHalfSum]
    exact Finset.sum_le_sum fun c _ => hMc_le c
  omega

theorem matchingNumber_le_tutteBerge {V : Type*} [Fintype V] (H : SimpleGraph V) (U : Finset V) :
    matchingNumber H ≤ U.card + compHalfSum H U ∧
    2 * matchingNumber H + oddCompCard H U ≤ Fintype.card V + U.card := by
  obtain ⟨M, hM, hMcard⟩ := exists_max_matching H
  have h1 : matchingNumber H ≤ U.card + compHalfSum H U :=
    hMcard ▸ matching_card_le_tutteBerge hM U
  have h2 := card_verts_eq_tutteBerge_decomp H U
  omega

/-- Component edge sum identity (`MINOR-2` fix: uses `(delGraph H U).induce c.supp` directly). -/
theorem card_edgeFinset_delGraph_eq_sum_components {V : Type*} [Fintype V]
    (H : SimpleGraph V) (U : Finset V) :
    (delGraph H U).edgeFinset.card =
      ∑ c : (delGraph H U).ConnectedComponent,
        ((delGraph H U).induce c.supp).edgeFinset.card := by
  let W := ((⊤ : H.Subgraph).deleteVerts (U : Set V)).verts
  let Ec : (delGraph H U).ConnectedComponent → Finset (Sym2 W) := fun c =>
    (delGraph H U).edgeFinset.filter fun e => ∀ v ∈ e, v ∈ c.supp
  have hE_eq : (delGraph H U).edgeFinset = Finset.univ.biUnion Ec := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Ec, Finset.mem_filter]
    constructor
    · intro he
      induction e using Sym2.ind with
      | _ x y =>
        have hadj : (delGraph H U).Adj x y :=
          (delGraph H U).mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
        refine ⟨(delGraph H U).connectedComponentMk x, he, fun v hv => ?_⟩
        rw [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl
        · rfl
        · exact (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm
    · rintro ⟨_, he, _⟩
      exact he
  have hEc_disj :
      Set.PairwiseDisjoint (↑(Finset.univ : Finset (delGraph H U).ConnectedComponent)) Ec := by
    intro c₁ _ c₂ _ hne
    change Disjoint (Ec c₁) (Ec c₂)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [Ec, Finset.mem_filter] at he₁ he₂
    induction e using Sym2.ind with
    | _ x y =>
      have hx₁ : x ∈ c₁.supp := he₁.2 x (Sym2.mem_mk_left x y)
      have hx₂ : x ∈ c₂.supp := he₂.2 x (Sym2.mem_mk_left x y)
      exact hne (ConnectedComponent.eq_of_common_vertex hx₁ hx₂)
  rw [hE_eq, Finset.card_biUnion (fun c₁ hc₁ c₂ hc₂ hne => hEc_disj hc₁ hc₂ hne)]
  refine Finset.sum_congr rfl fun c _ => ?_
  symm
  refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : (delGraph H U).Adj x.1 y.1 := by
        simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] using he
      simp only [Ec, Finset.mem_filter, Sym2.map_mk, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet]
      refine ⟨hadj, fun v hv => ?_⟩
      rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact x.2
      · exact y.2
  · intro e₁ _ e₂ _ heq
    exact Sym2.map.injective Subtype.val_injective heq
  · intro e he
    simp only [Ec, Finset.mem_filter] at he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : (delGraph H U).Adj x y :=
        (delGraph H U).mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he.1)
      have hx : x ∈ c.supp := he.2 x (Sym2.mem_mk_left x y)
      have hy : y ∈ c.supp := he.2 y (Sym2.mem_mk_right x y)
      refine ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ?_, by simp⟩
      simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] using hadj

/-- Subcase 4.0 & `|U| = 5` helper (`MAJOR-2` fix): `compHalfSum = 0` forces `delGraph` edgeless. -/
lemma delGraph_edges_zero_of_compHalfSum_zero {V : Type*} [Fintype V]
    (H : SimpleGraph V) (U : Finset V) (h0 : compHalfSum H U = 0) :
    (delGraph H U).edgeFinset.card = 0 := by
  rw [card_edgeFinset_delGraph_eq_sum_components]
  refine Finset.sum_eq_zero fun c _ => ?_
  have hc0 : c.supp.ncard / 2 = 0 := by
    have h := (Finset.sum_eq_zero_iff.mp h0) c (Finset.mem_univ c)
    exact h
  have hc_card : Fintype.card c.supp = c.supp.ncard := by
    rw [← card_compFinset_eq_ncard H U c, ← Fintype.card_coe (compFinset H U c)]
    exact Fintype.card_congr
      { toFun := fun v => ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩⟩
        invFun := fun v => ⟨v.1, (Finset.mem_filter.mp v.2).2⟩
        left_inv := fun v => Subtype.ext rfl
        right_inv := fun v => Subtype.ext rfl }
  have hle : ((delGraph H U).induce c.supp).edgeFinset.card ≤ (Fintype.card c.supp).choose 2 :=
    SimpleGraph.card_edgeFinset_le_card_choose_two
  have hle1 : Fintype.card c.supp ≤ 1 := by omega
  have hch : (Fintype.card c.supp).choose 2 = 0 := by
    rcases (by omega : Fintype.card c.supp = 0 ∨ Fintype.card c.supp = 1) with h | h <;> simp [h]
  omega


end

end KGen
