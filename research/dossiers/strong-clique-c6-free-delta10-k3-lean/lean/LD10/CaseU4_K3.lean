/-
  `LD10/CaseU4_K3.lean`: Permanent Lemma P10-B (`|U| = 4`, `H[C₀] ≅ K₃`, `7 ≤ Δ`).
  Implements `PROOF_1B_D10.md` §3.1–§3.3:
  - Lemma B1 (`exists_unique_comp_k3_or_le_two`, with explicit `E(H - U) = E(H[C₀])`)
  - Lemmas B2–B6 (Claims A, B, C, D1, D2, D3)
  - Theorem B7 (`case_U_eq_4_k3_killer`, non-double-counted edge bound for `7 ≤ Δ`)
-/

import LD3.CommonC6
import LD3.CaseU4

namespace LD10

open scoped Classical
open SimpleGraph CCKP43 LD3

/-! ### Private K₃, Cycle, Strong-Adjacency, and Edge-Counting Helpers -/

private lemma k3_adj_of_ne {V : Type*} {G : SimpleGraph V} {S : Finset (Sym2 V)}
    (hS : IsStrongCliqueSet G S) {C₀ : Finset V} {p q r : V}
    (hC₀ : C₀ = {p, q, r})
    (hpqH : (edgeInducedGraph G S hS.1).Adj p q)
    (hqrH : (edgeInducedGraph G S hS.1).Adj q r)
    (hrpH : (edgeInducedGraph G S hS.1).Adj r p)
    {x y : V} (hx : x ∈ C₀) (hy : y ∈ C₀) (hxy : x ≠ y) :
    (edgeInducedGraph G S hS.1).Adj x y ∧ G.Adj x y := by
  have hH_le := edgeInducedGraph_le G S hS.1
  rw [hC₀] at hx hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  have hadjH : (edgeInducedGraph G S hS.1).Adj x y := by
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact hpqH
    · exact hrpH.symm
    · exact hpqH.symm
    · exact absurd rfl hxy
    · exact hqrH
    · exact hrpH
    · exact hqrH.symm
    · exact absurd rfl hxy
  exact ⟨hadjH, hH_le hadjH⟩

private lemma exists_third_in_k3 {V : Type*} {C₀ : Finset V} {p q r : V}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hC₀ : C₀ = {p, q, r})
    {p' q' : V} (hp' : p' ∈ C₀) (hq' : q' ∈ C₀) (hne : p' ≠ q') :
    ∃ r' ∈ C₀, r' ≠ p' ∧ r' ≠ q' := by
  have hC₀_card : C₀.card = 3 := by
    rw [hC₀, Finset.card_insert_of_notMem (by simp [hpq, hpr]),
      Finset.card_insert_of_notMem (by simp [hqr]), Finset.card_singleton]
  have hq'_er : q' ∈ C₀.erase p' := Finset.mem_erase.mpr ⟨hne.symm, hq'⟩
  have hcard : ((C₀.erase p').erase q').card = 1 := by
    rw [Finset.card_erase_of_mem hq'_er, Finset.card_erase_of_mem hp', hC₀_card]
  obtain ⟨r', hr'⟩ := Finset.card_pos.mp (by omega : 0 < ((C₀.erase p').erase q').card)
  have hr'q : r' ≠ q' := (Finset.mem_erase.mp hr').1
  have hr'p : r' ≠ p' := (Finset.mem_erase.mp (Finset.mem_erase.mp hr').2).1
  have hr'C : r' ∈ C₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr').2).2
  exact ⟨r', hr'C, hr'p, hr'q⟩

private lemma k3_reorder_from_mem {V : Type*} {G : SimpleGraph V} {S : Finset (Sym2 V)}
    (hS : IsStrongCliqueSet G S) {C₀ : Finset V} {p q r : V}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hC₀ : C₀ = {p, q, r})
    (hpqH : (edgeInducedGraph G S hS.1).Adj p q)
    (hqrH : (edgeInducedGraph G S hS.1).Adj q r)
    (hrpH : (edgeInducedGraph G S hS.1).Adj r p)
    {p' : V} (hp' : p' ∈ C₀) :
    ∃ q' r' : V, p' ≠ q' ∧ p' ≠ r' ∧ q' ≠ r' ∧ C₀ = {p', q', r'} ∧
      (edgeInducedGraph G S hS.1).Adj p' q' ∧
      (edgeInducedGraph G S hS.1).Adj q' r' ∧
      (edgeInducedGraph G S hS.1).Adj r' p' := by
  have hC₀_card : C₀.card = 3 := by
    rw [hC₀, Finset.card_insert_of_notMem (by simp [hpq, hpr]),
      Finset.card_insert_of_notMem (by simp [hqr]), Finset.card_singleton]
  have her_card : (C₀.erase p').card = 2 := by
    rw [Finset.card_erase_of_mem hp', hC₀_card]
  obtain ⟨q', r', hqr', her_eq⟩ := Finset.card_eq_two.mp her_card
  have hmem_er : ∀ x : V, x ∈ C₀.erase p' ↔ x = q' ∨ x = r' := by
    intro x
    rw [her_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton]
  have hq'_er : q' ∈ C₀.erase p' := (hmem_er q').mpr (Or.inl rfl)
  have hr'_er : r' ∈ C₀.erase p' := (hmem_er r').mpr (Or.inr rfl)
  have hq'p' : q' ≠ p' := (Finset.mem_erase.mp hq'_er).1
  have hr'p' : r' ≠ p' := (Finset.mem_erase.mp hr'_er).1
  have hq'C : q' ∈ C₀ := (Finset.mem_erase.mp hq'_er).2
  have hr'C : r' ∈ C₀ := (Finset.mem_erase.mp hr'_er).2
  have hC₀' : C₀ = {p', q', r'} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      by_cases hxp : x = p'
      · exact Or.inl hxp
      · exact Or.inr ((hmem_er x).mp (Finset.mem_erase.mpr ⟨hxp, hx⟩))
    · rintro (rfl | rfl | rfl) <;> assumption
  exact ⟨q', r', hq'p'.symm, hr'p'.symm, hqr', hC₀',
    (k3_adj_of_ne hS hC₀ hpqH hqrH hrpH hp' hq'C hq'p'.symm).1,
    (k3_adj_of_ne hS hC₀ hpqH hqrH hrpH hq'C hr'C hqr').1,
    (k3_adj_of_ne hS hC₀ hpqH hqrH hrpH hr'C hp' hr'p').1⟩

private lemma exists_distinct_mem_of_card_union_ge_two {V : Type*} {A B : Finset V}
    (hA : A.Nonempty) (hB : B.Nonempty) (h2 : 2 ≤ (A ∪ B).card) :
    ∃ a ∈ A, ∃ b ∈ B, a ≠ b := by
  by_cases hB2 : 2 ≤ B.card
  · obtain ⟨a, ha⟩ := hA
    have hcard : 0 < (B.erase a).card := by
      by_cases haB : a ∈ B
      · rw [Finset.card_erase_of_mem haB]; omega
      · rw [Finset.erase_eq_of_notMem haB]; omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hcard
    exact ⟨a, ha, b, (Finset.mem_erase.mp hb).2, (Finset.mem_erase.mp hb).1.symm⟩
  · have hB1 : B.card = 1 := by
      have := Finset.card_pos.mpr hB
      omega
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hB1
    have hA_er : (A.erase b).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hsub : A ∪ ({b} : Finset V) ⊆ {b} := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxA | hxb
        · by_contra hne
          have hx_er : x ∈ A.erase b := Finset.mem_erase.mpr ⟨Finset.mem_singleton.not.mp hne, hxA⟩
          rw [hempty] at hx_er
          exact Finset.notMem_empty x hx_er
        · exact hxb
      have hle := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hle
      omega
    obtain ⟨a, ha⟩ := hA_er
    exact ⟨a, (Finset.mem_erase.mp ha).2, b, Finset.mem_singleton_self b,
      (Finset.mem_erase.mp ha).1⟩

private lemma union_ge_two_or_common_singleton {V : Type*} {A B : Finset V}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    (∃ a ∈ A, ∃ b ∈ B, a ≠ b) ∨ ∃ p' : V, p' ∈ A ∧ p' ∈ B ∧ A = {p'} ∧ B = {p'} := by
  by_cases h2 : 2 ≤ (A ∪ B).card
  · exact Or.inl (exists_distinct_mem_of_card_union_ge_two hA hB h2)
  · right
    have hpos : 1 ≤ (A ∪ B).card := by
      obtain ⟨a, ha⟩ := hA
      exact Finset.one_le_card.mpr ⟨a, Finset.mem_union_left B ha⟩
    have h1 : (A ∪ B).card = 1 := by omega
    obtain ⟨p', hp'_eq⟩ := Finset.card_eq_one.mp h1
    have hsubA : A ⊆ {p'} := hp'_eq ▸ Finset.subset_union_left
    have hsubB : B ⊆ {p'} := hp'_eq ▸ Finset.subset_union_right
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    have hp'A : p' ∈ A := (Finset.mem_singleton.mp (hsubA ha)) ▸ ha
    have hp'B : p' ∈ B := (Finset.mem_singleton.mp (hsubB hb)) ▸ hb
    exact ⟨p', hp'A, hp'B,
      Finset.eq_of_subset_of_card_le hsubA
        (by rw [Finset.card_singleton]; exact Finset.one_le_card.mpr ⟨p', hp'A⟩),
      Finset.eq_of_subset_of_card_le hsubB
        (by rw [Finset.card_singleton]; exact Finset.one_le_card.mpr ⟨p', hp'B⟩)⟩

private lemma false_of_six_cycle {V : Type*} {G : SimpleGraph V} (hC6 : IsC6Free G)
    (v₁ v₂ v₃ v₄ v₅ v₆ : V)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅) (h16 : v₁ ≠ v₆)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅) (h26 : v₂ ≠ v₆)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h36 : v₃ ≠ v₆)
    (h45 : v₄ ≠ v₅) (h46 : v₄ ≠ v₆)
    (h56 : v₅ ≠ v₆)
    (e12 : G.Adj v₁ v₂) (e23 : G.Adj v₂ v₃) (e34 : G.Adj v₃ v₄)
    (e45 : G.Adj v₄ v₅) (e56 : G.Adj v₅ v₆) (e61 : G.Adj v₆ v₁) : False := by
  have hnd : [v₁, v₂, v₃, v₄, v₅, v₆].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩,
      ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56⟩
  have hchain : [v₁, v₂, v₃, v₄, v₅, v₆].IsChain G.Adj := by
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨e12, e23, e34, e45, e56⟩
  have hclose : G.Adj
      ([v₁, v₂, v₃, v₄, v₅, v₆].getLast (by simp))
      ([v₁, v₂, v₃, v₄, v₅, v₆].head (by simp)) := by
    simpa using e61
  exact hC6 (list_to_isCycle [v₁, v₂, v₃, v₄, v₅, v₆] (by simp) hnd hchain hclose)

private lemma strongAdj_disjoint_pair {V : Type*} {G : SimpleGraph V} {S : Finset (Sym2 V)}
    (hS : IsStrongCliqueSet G S) {u w a b : V}
    (huw : (edgeInducedGraph G S hS.1).Adj u w)
    (hab : (edgeInducedGraph G S hS.1).Adj a b)
    (hua : u ≠ a) (hub : u ≠ b) (hwa : w ≠ a) (hwb : w ≠ b)
    (hnua : ¬ G.Adj u a) (hnub : ¬ G.Adj u b) :
    G.Adj w a ∨ G.Adj w b := by
  obtain ⟨x, y, hx, hy, hxy⟩ := hS.2 s(u, w) huw s(a, b) hab
  rw [Sym2.mem_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rcases hxy with h | h
    · exact absurd h hua
    · exact absurd h hnua
  · rcases hxy with h | h
    · exact absurd h hub
    · exact absurd h hnub
  · rcases hxy with h | h
    · exact absurd h hwa
    · exact Or.inl h
  · rcases hxy with h | h
    · exact absurd h hwb
    · exact Or.inr h

private lemma ne_of_mem_disj {V : Type*} {A B : Finset V} (h : Disjoint A B)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) : a ≠ b :=
  fun heq => Finset.disjoint_left.mp h ha (heq ▸ hb)

private lemma mem_I₀_parts {V : Type*} [Fintype V] {U C₀ : Finset V} {x : V}
    (hx : x ∈ (Finset.univ \ U) \ C₀) : x ∉ U ∧ x ∉ C₀ :=
  ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2, (Finset.mem_sdiff.mp hx).2⟩

private lemma card_edge_filter_incident_le {V : Type*} [Fintype V] (H : SimpleGraph V)
    (A : Finset V) :
    (H.edgeFinset.filter fun e => ∃ a ∈ A, a ∈ e).card ≤ ∑ a ∈ A, H.degree a := by
  let T := A.biUnion fun a => (H.neighborFinset a).image fun b => s(a, b)
  have hsub : (H.edgeFinset.filter fun e => ∃ a ∈ A, a ∈ e) ⊆ T := by
    intro e he
    obtain ⟨heH, a, haA, hae⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : H.Adj x y := H.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp heH)
      rw [Finset.mem_biUnion]
      rcases Sym2.mem_iff.mp hae with hax | hay
      · subst hax
        exact ⟨a, haA, Finset.mem_image.mpr
          ⟨y, (H.mem_neighborFinset a y).mpr hadj, rfl⟩⟩
      · subst hay
        exact ⟨a, haA, Finset.mem_image.mpr
          ⟨x, (H.mem_neighborFinset a x).mpr hadj.symm, Sym2.eq_swap⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine Finset.sum_le_sum fun a _ => Finset.card_image_le.trans ?_
  rw [SimpleGraph.card_neighborFinset_eq_degree]

private lemma card_edge_filter_between_le {V : Type*} [Fintype V] (H : SimpleGraph V)
    {A B : Finset V} (hAB : Disjoint A B) :
    (H.edgeFinset.filter fun e => (∃ a ∈ A, a ∈ e) ∧ (∃ b ∈ B, b ∈ e)).card ≤
      ∑ a ∈ A, (H.neighborFinset a ∩ B).card := by
  let T := A.biUnion fun a => (H.neighborFinset a ∩ B).image fun b => s(a, b)
  have hsub : (H.edgeFinset.filter fun e => (∃ a ∈ A, a ∈ e) ∧ (∃ b ∈ B, b ∈ e)) ⊆ T := by
    intro e he
    obtain ⟨heH, ⟨a, haA, hae⟩, ⟨b, hbB, hbe⟩⟩ := Finset.mem_filter.mp he
    have hab : a ≠ b := ne_of_mem_disj hAB haA hbB
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : H.Adj x y := H.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp heH)
      rw [Finset.mem_biUnion]
      rcases Sym2.mem_iff.mp hae with hax | hay <;> rcases Sym2.mem_iff.mp hbe with hbx | hby
      · exact absurd (hax.trans hbx.symm) hab
      · subst hax hby
        exact ⟨a, haA, Finset.mem_image.mpr
          ⟨b, Finset.mem_inter.mpr ⟨(H.mem_neighborFinset a b).mpr hadj, hbB⟩, rfl⟩⟩
      · subst hay hbx
        exact ⟨a, haA, Finset.mem_image.mpr
          ⟨b, Finset.mem_inter.mpr ⟨(H.mem_neighborFinset a b).mpr hadj.symm, hbB⟩,
            Sym2.eq_swap⟩⟩
      · exact absurd (hay.trans hby.symm) hab
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  exact Finset.sum_le_sum fun a _ => Finset.card_image_le

/-! ### Lemma B1: Structural Dichotomy at `compHalfSum H U = 1` -/

/-- **Lemma B1 (`PROOF_1B_D10.md` §3.1):** Reuses `LD3.exists_unique_comp_of_compHalfSum_one`
    and exposes BOTH the explicit `E(H - U) = E(H[C₀])` membership property (`hdel_mem`)
    AND the dichotomy `|E(H[C₀])| ≤ 2 ∨ H[C₀] ≅ K₃`. -/
theorem exists_unique_comp_k3_or_le_two {V : Type*} [Fintype V]
    (H : SimpleGraph V) (U : Finset V) (h1 : compHalfSum H U = 1) :
    ∃ (C₀ : Finset V),
      Disjoint U C₀ ∧ C₀.card ≤ 3 ∧
      (H.induce (C₀ : Set V)).edgeFinset.card ≤ 3 ∧
      (delGraph H U).edgeFinset.card = (H.induce (C₀ : Set V)).edgeFinset.card ∧
      (∀ x y : V, x ∉ U → y ∉ U → H.Adj x y → x ∈ C₀ ∧ y ∈ C₀) ∧
      ((H.induce (C₀ : Set V)).edgeFinset.card ≤ 2 ∨
       ∃ p q r : V, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ C₀ = {p, q, r} ∧
         H.Adj p q ∧ H.Adj q r ∧ H.Adj r p) := by
  obtain ⟨C₀, hdisj, hcard, he_le, hdel⟩ := exists_unique_comp_of_compHalfSum_one H U h1
  let W := ((⊤ : H.Subgraph).deleteVerts (U : Set V)).verts
  let ι : C₀ → W := fun x =>
    ⟨x.1, Set.mem_univ _, Finset.disjoint_right.mp hdisj x.2⟩
  have hι_inj : Function.Injective ι := fun x y h => Subtype.ext (congrArg (fun z : W => z.1) h)
  let E_img : Finset (Sym2 W) := (H.induce (C₀ : Set V)).edgeFinset.image (Sym2.map ι)
  have himg_sub : E_img ⊆ (delGraph H U).edgeFinset := by
    intro e' he'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : H.Adj x.1 y.1 := by
        simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj]
          using he
      rw [Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      simp [delGraph, ι, Finset.disjoint_right.mp hdisj x.2,
        Finset.disjoint_right.mp hdisj y.2, hadj]
  have himg_card : E_img.card = (H.induce (C₀ : Set V)).edgeFinset.card :=
    Finset.card_image_of_injective _ (Sym2.map.injective hι_inj)
  have himg_eq : E_img = (delGraph H U).edgeFinset :=
    Finset.eq_of_subset_of_card_le himg_sub (by omega)
  have hdel_mem : ∀ x y : V, x ∉ U → y ∉ U → H.Adj x y → x ∈ C₀ ∧ y ∈ C₀ := by
    intro x y hxU hyU hadj
    have hxW : x ∈ W := ⟨Set.mem_univ _, hxU⟩
    have hyW : y ∈ W := ⟨Set.mem_univ _, hyU⟩
    have hmem_del : s(⟨x, hxW⟩, ⟨y, hyW⟩) ∈ (delGraph H U).edgeFinset := by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      simp [delGraph, hxU, hyU, hadj]
    rw [← himg_eq, Finset.mem_image] at hmem_del
    obtain ⟨e, _, he_eq⟩ := hmem_del
    induction e using Sym2.ind with
    | _ a b =>
      rw [Sym2.map_mk, Sym2.eq_iff] at he_eq
      rcases he_eq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hax : a.1 = x := congrArg (fun z : W => z.1) ha
        have hby : b.1 = y := congrArg (fun z : W => z.1) hb
        exact ⟨hax ▸ a.2, hby ▸ b.2⟩
      · have hbx : b.1 = x := congrArg (fun z : W => z.1) hb
        have hay : a.1 = y := congrArg (fun z : W => z.1) ha
        exact ⟨hbx ▸ b.2, hay ▸ a.2⟩
  refine ⟨C₀, hdisj, hcard, he_le, hdel, hdel_mem, ?_⟩
  rcases (by omega : (H.induce (C₀ : Set V)).edgeFinset.card ≤ 2 ∨
      (H.induce (C₀ : Set V)).edgeFinset.card = 3) with hle2 | heq3
  · exact Or.inl hle2
  · right
    have hk2 : (H.induce (C₀ : Set V)).edgeFinset.card ≤ C₀.card.choose 2 := by
      have h := SimpleGraph.card_edgeFinset_le_card_choose_two (G := H.induce (C₀ : Set V))
      have hcard_coe : Fintype.card (C₀ : Set V) = C₀.card := Fintype.card_coe C₀
      rwa [hcard_coe] at h
    have hC₀_eq3 : C₀.card = 3 := by
      rcases (by omega : C₀.card = 0 ∨ C₀.card = 1 ∨ C₀.card = 2 ∨ C₀.card = 3) with
        h | h | h | h
      · rw [h] at hk2; exact absurd hk2 (by rw [heq3]; decide)
      · rw [h] at hk2; exact absurd hk2 (by rw [heq3]; decide)
      · rw [h] at hk2; exact absurd hk2 (by rw [heq3]; decide)
      · exact h
    obtain ⟨p, q, r, hpq, hpr, hqr, hC₀⟩ := Finset.card_eq_three.mp hC₀_eq3
    have hpC : p ∈ C₀ := by simp [hC₀]
    have hqC : q ∈ C₀ := by simp [hC₀]
    have hrC : r ∈ C₀ := by simp [hC₀]
    let spq : Sym2 (C₀ : Set V) := s(⟨p, hpC⟩, ⟨q, hqC⟩)
    let sqr : Sym2 (C₀ : Set V) := s(⟨q, hqC⟩, ⟨r, hrC⟩)
    let srp : Sym2 (C₀ : Set V) := s(⟨r, hrC⟩, ⟨p, hpC⟩)
    let T₃ : Finset (Sym2 (C₀ : Set V)) := {spq, sqr, srp}
    have hsub : (H.induce (C₀ : Set V)).edgeFinset ⊆ T₃ := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : H.Adj a.1 b.1 := by
          simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj]
            using he
        have hne : a.1 ≠ b.1 := H.ne_of_adj hadj
        have ha : a.1 ∈ ({p, q, r} : Finset V) := hC₀ ▸ a.2
        have hb : b.1 ∈ ({p, q, r} : Finset V) := hC₀ ▸ b.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        simp only [T₃, Finset.mem_insert, Finset.mem_singleton, spq, sqr, srp]
        rcases ha with ha_eq | ha_eq | ha_eq <;> rcases hb with hb_eq | hb_eq | hb_eq
        · exact absurd (ha_eq.trans hb_eq.symm) hne
        · left; exact congrArg₂ (fun u v : C₀ => s(u, v)) (Subtype.ext ha_eq) (Subtype.ext hb_eq)
        · right; right; rw [Sym2.eq_swap]
          exact congrArg₂ (fun u v : C₀ => s(u, v)) (Subtype.ext hb_eq) (Subtype.ext ha_eq)
        · left; rw [Sym2.eq_swap]
          exact congrArg₂ (fun u v : C₀ => s(u, v)) (Subtype.ext hb_eq) (Subtype.ext ha_eq)
        · exact absurd (ha_eq.trans hb_eq.symm) hne
        · right; left; exact congrArg₂ (fun u v : C₀ => s(u, v)) (Subtype.ext ha_eq) (Subtype.ext hb_eq)
        · right; right; exact congrArg₂ (fun u v : C₀ => s(u, v)) (Subtype.ext ha_eq) (Subtype.ext hb_eq)
        · right; left; rw [Sym2.eq_swap]
          exact congrArg₂ (fun u v : C₀ => s(u, v)) (Subtype.ext hb_eq) (Subtype.ext ha_eq)
        · exact absurd (ha_eq.trans hb_eq.symm) hne
    have hT₃_card : T₃.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    have hE_eq : (H.induce (C₀ : Set V)).edgeFinset = T₃ :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hmem_adj : ∀ {x y : V} {hx : x ∈ C₀} {hy : y ∈ C₀},
        s(⟨x, hx⟩, ⟨y, hy⟩) ∈ T₃ → H.Adj x y := by
      intro x y hx hy hm
      rw [← hE_eq, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj]
        at hm
      exact hm
    exact ⟨p, q, r, hpq, hpr, hqr, hC₀,
      hmem_adj (hx := hpC) (hy := hqC) (by simp [T₃, spq]),
      hmem_adj (hx := hqC) (hy := hrC) (by simp [T₃, sqr]),
      hmem_adj (hx := hrC) (hy := hpC) (by simp [T₃, srp])⟩

/-! ### Lemmas B2–B6: Claims A–D for `H[C₀] ≅ K₃` -/

/-- **Lemma B2 (`PROOF_1B_D10.md` §3.2, Claim A):** `u ∈ U_{≥2} → (G.neighborFinset u ∩ C₀).Nonempty`. -/
lemma u4_k3_claimA_nonempty_C0_nbr {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S) (hC6 : IsC6Free G)
    {U C₀ : Finset V} (hdisj : Disjoint U C₀)
    {p q r : V} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hC₀ : C₀ = {p, q, r})
    (hpqH : (edgeInducedGraph G S hS.1).Adj p q)
    (hqrH : (edgeInducedGraph G S hS.1).Adj q r)
    (hrpH : (edgeInducedGraph G S hS.1).Adj r p)
    {u : V} (hu : u ∈ U)
    (hNu : 2 ≤ ((edgeInducedGraph G S hS.1).neighborFinset u ∩ ((Finset.univ \ U) \ C₀)).card) :
    (G.neighborFinset u ∩ C₀).Nonempty := by
  let H := edgeInducedGraph G S hS.1
  let I₀ := (Finset.univ \ U) \ C₀
  have hH_le : H ≤ G := edgeInducedGraph_le G S hS.1
  have hC₀_card : C₀.card = 3 := by
    rw [hC₀, Finset.card_insert_of_notMem (by simp [hpq, hpr]),
      Finset.card_insert_of_notMem (by simp [hqr]), Finset.card_singleton]
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hno_uC : ∀ z ∈ C₀, ¬ G.Adj u z := by
    intro z hzC hadj
    have hmem : z ∈ G.neighborFinset u ∩ C₀ :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u z).mpr hadj, hzC⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty z hmem
  have hw_deg2 : ∀ w ∈ H.neighborFinset u ∩ I₀, 2 ≤ (G.neighborFinset w ∩ C₀).card := by
    intro w hw
    have hwH : H.Adj u w := (H.mem_neighborFinset u w).mp (Finset.mem_inter.mp hw).1
    have hwI : w ∈ I₀ := (Finset.mem_inter.mp hw).2
    have ⟨_, hwC⟩ := mem_I₀_parts hwI
    by_contra hle1
    have hdiff : 2 ≤ (C₀ \ (G.neighborFinset w ∩ C₀)).card := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right :
        G.neighborFinset w ∩ C₀ ⊆ C₀)
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (C₀ \ (G.neighborFinset w ∩ C₀)).card)
    have haC : a ∈ C₀ := (Finset.mem_sdiff.mp ha).1
    have hbC : b ∈ C₀ := (Finset.mem_sdiff.mp hb).1
    have hnwa : ¬ G.Adj w a := fun hadj =>
      (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w a).mpr hadj, haC⟩)
    have hnwb : ¬ G.Adj w b := fun hadj =>
      (Finset.mem_sdiff.mp hb).2 (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w b).mpr hadj, hbC⟩)
    have habH : H.Adj a b := (k3_adj_of_ne hS hC₀ hpqH hqrH hrpH haC hbC hab).1
    have hua : u ≠ a := ne_of_mem_disj hdisj hu haC
    have hub : u ≠ b := ne_of_mem_disj hdisj hu hbC
    have hwa : w ≠ a := fun h => hwC (h ▸ haC)
    have hwb : w ≠ b := fun h => hwC (h ▸ hbC)
    rcases strongAdj_disjoint_pair hS hwH habH hua hub hwa hwb (hno_uC a haC) (hno_uC b hbC) with
      h | h
    · exact hnwa h
    · exact hnwb h
  have hNu' : 2 ≤ (H.neighborFinset u ∩ I₀).card := hNu
  obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := Finset.one_lt_card.mp (by omega : 1 < (H.neighborFinset u ∩ I₀).card)
  have hw₁_deg := hw_deg2 w₁ hw₁
  have hw₂_deg := hw_deg2 w₂ hw₂
  obtain ⟨p', hp'⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset w₁ ∩ C₀).card)
  have hp'_er : 1 ≤ ((G.neighborFinset w₂ ∩ C₀).erase p').card := by
    by_cases hmem : p' ∈ G.neighborFinset w₂ ∩ C₀
    · rw [Finset.card_erase_of_mem hmem]; omega
    · rw [Finset.erase_eq_of_notMem hmem]; omega
  obtain ⟨q', hq'_er⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset w₂ ∩ C₀).erase p').card)
  have hq'p' : q' ≠ p' := (Finset.mem_erase.mp hq'_er).1
  have hq' : q' ∈ G.neighborFinset w₂ ∩ C₀ := (Finset.mem_erase.mp hq'_er).2
  have hp'C : p' ∈ C₀ := (Finset.mem_inter.mp hp').2
  have hq'C : q' ∈ C₀ := (Finset.mem_inter.mp hq').2
  obtain ⟨r', hr'C, hr'p', hr'q'⟩ := exists_third_in_k3 hpq hpr hqr hC₀ hp'C hq'C hq'p'.symm
  have hw₁I : w₁ ∈ I₀ := (Finset.mem_inter.mp hw₁).2
  have hw₂I : w₂ ∈ I₀ := (Finset.mem_inter.mp hw₂).2
  have ⟨hw₁U, hw₁C⟩ := mem_I₀_parts hw₁I
  have ⟨hw₂U, hw₂C⟩ := mem_I₀_parts hw₂I
  have huw₁ : G.Adj u w₁ := hH_le ((H.mem_neighborFinset u w₁).mp (Finset.mem_inter.mp hw₁).1)
  have huw₂ : G.Adj u w₂ := hH_le ((H.mem_neighborFinset u w₂).mp (Finset.mem_inter.mp hw₂).1)
  have hw₁p' : G.Adj w₁ p' := (G.mem_neighborFinset w₁ p').mp (Finset.mem_inter.mp hp').1
  have hw₂q' : G.Adj w₂ q' := (G.mem_neighborFinset w₂ q').mp (Finset.mem_inter.mp hq').1
  have hp'r'_adj : G.Adj p' r' := (k3_adj_of_ne hS hC₀ hpqH hqrH hrpH hp'C hr'C hr'p'.symm).2
  have hr'q'_adj : G.Adj r' q' := (k3_adj_of_ne hS hC₀ hpqH hqrH hrpH hr'C hq'C hr'q').2
  exact false_of_six_cycle hC6 u w₁ p' r' q' w₂
    (fun h => hw₁U (h ▸ hu)) (ne_of_mem_disj hdisj hu hp'C) (ne_of_mem_disj hdisj hu hr'C)
    (ne_of_mem_disj hdisj hu hq'C) (fun h => hw₂U (h ▸ hu))
    (fun h => hw₁C (h ▸ hp'C)) (fun h => hw₁C (h ▸ hr'C)) (fun h => hw₁C (h ▸ hq'C)) hw12
    hr'p'.symm hq'p'.symm (fun h => hw₂C (h.symm ▸ hp'C))
    hr'q' (fun h => hw₂C (h.symm ▸ hr'C)) (fun h => hw₂C (h.symm ▸ hq'C))
    huw₁ hw₁p' hp'r'_adj hr'q'_adj hw₂q'.symm huw₂.symm

/-- **Lemma B3 (`PROOF_1B_D10.md` §3.2, Claim B):** `c_u = 1` rigidity on `N_u^0`. -/
lemma u4_k3_claimB_unique_C0_nbr {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S) (hC6 : IsC6Free G)
    {U C₀ : Finset V} (hdisj : Disjoint U C₀)
    {p q r : V} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hC₀ : C₀ = {p, q, r})
    (hpqH : (edgeInducedGraph G S hS.1).Adj p q)
    (hqrH : (edgeInducedGraph G S hS.1).Adj q r)
    (hrpH : (edgeInducedGraph G S hS.1).Adj r p)
    {u : V} (hu : u ∈ U)
    (hNu : 2 ≤ ((edgeInducedGraph G S hS.1).neighborFinset u ∩ ((Finset.univ \ U) \ C₀)).card)
    (hCu : G.neighborFinset u ∩ C₀ = {p}) :
    ∃ qu : V, (qu = q ∨ qu = r) ∧
      ∀ w ∈ (edgeInducedGraph G S hS.1).neighborFinset u ∩ ((Finset.univ \ U) \ C₀),
        G.Adj w qu ∧ G.neighborFinset w ∩ ({q, r} : Finset V) = {qu} := by
  let H := edgeInducedGraph G S hS.1
  let I₀ := (Finset.univ \ U) \ C₀
  have hH_le : H ≤ G := edgeInducedGraph_le G S hS.1
  have hpC : p ∈ C₀ := by simp [hC₀]
  have hqC : q ∈ C₀ := by simp [hC₀]
  have hrC : r ∈ C₀ := by simp [hC₀]
  have hnuq : ¬ G.Adj u q := by
    intro hadj
    have hmem : q ∈ G.neighborFinset u ∩ C₀ :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u q).mpr hadj, hqC⟩
    rw [hCu, Finset.mem_singleton] at hmem
    exact hpq hmem.symm
  have hnur : ¬ G.Adj u r := by
    intro hadj
    have hmem : r ∈ G.neighborFinset u ∩ C₀ :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u r).mpr hadj, hrC⟩
    rw [hCu, Finset.mem_singleton] at hmem
    exact hpr hmem.symm
  have hw_qr : ∀ w ∈ H.neighborFinset u ∩ I₀, G.Adj w q ∨ G.Adj w r := by
    intro w hw
    have hwH : H.Adj u w := (H.mem_neighborFinset u w).mp (Finset.mem_inter.mp hw).1
    have ⟨_, hwC⟩ := mem_I₀_parts (Finset.mem_inter.mp hw).2
    exact strongAdj_disjoint_pair hS hwH hqrH
      (ne_of_mem_disj hdisj hu hqC) (ne_of_mem_disj hdisj hu hrC)
      (fun h => hwC (h ▸ hqC)) (fun h => hwC (h ▸ hrC)) hnuq hnur
  have hno_cross : ∀ w₁ ∈ H.neighborFinset u ∩ I₀, ∀ w₂ ∈ H.neighborFinset u ∩ I₀,
      w₁ ≠ w₂ → G.Adj w₁ q → G.Adj w₂ r → False := by
    intro w₁ hw₁ w₂ hw₂ h12 hw₁q hw₂r
    have ⟨hw₁U, hw₁C⟩ := mem_I₀_parts (Finset.mem_inter.mp hw₁).2
    have ⟨hw₂U, hw₂C⟩ := mem_I₀_parts (Finset.mem_inter.mp hw₂).2
    have huw₁ : G.Adj u w₁ := hH_le ((H.mem_neighborFinset u w₁).mp (Finset.mem_inter.mp hw₁).1)
    have huw₂ : G.Adj u w₂ := hH_le ((H.mem_neighborFinset u w₂).mp (Finset.mem_inter.mp hw₂).1)
    exact false_of_six_cycle hC6 u w₁ q p r w₂
      (fun h => hw₁U (h ▸ hu)) (ne_of_mem_disj hdisj hu hqC) (ne_of_mem_disj hdisj hu hpC)
      (ne_of_mem_disj hdisj hu hrC) (fun h => hw₂U (h ▸ hu))
      (fun h => hw₁C (h ▸ hqC)) (fun h => hw₁C (h ▸ hpC)) (fun h => hw₁C (h ▸ hrC)) h12
      hpq.symm hqr (fun h => hw₂C (h.symm ▸ hqC))
      hpr (fun h => hw₂C (h.symm ▸ hpC)) (fun h => hw₂C (h.symm ▸ hrC))
      huw₁ hw₁q (hH_le hpqH).symm (hH_le hrpH).symm hw₂r.symm huw₂.symm
  have hfixed : ∀ {q₁ q₂ : V}, ((q₁ = q ∧ q₂ = r) ∨ (q₁ = r ∧ q₂ = q)) →
      (∀ w ∈ H.neighborFinset u ∩ I₀, G.Adj w q₁ ∨ G.Adj w q₂) →
      (∀ w₁ ∈ H.neighborFinset u ∩ I₀, ∀ w₂ ∈ H.neighborFinset u ∩ I₀,
        w₁ ≠ w₂ → G.Adj w₁ q₁ → G.Adj w₂ q₂ → False) →
      ∀ {w₀ w₁ : V}, w₀ ∈ H.neighborFinset u ∩ I₀ → w₁ ∈ H.neighborFinset u ∩ I₀ → w₀ ≠ w₁ →
      G.Adj w₀ q₁ →
      ∀ w ∈ H.neighborFinset u ∩ I₀, G.Adj w q₁ ∧ G.neighborFinset w ∩ ({q, r} : Finset V) = {q₁} := by
    intro q₁ q₂ hqr_cases hdisp hcross w₀ w₁ hw₀ hw₁ h01 hw₀q₁
    have hw₁q₂ : ¬ G.Adj w₁ q₂ := fun h => hcross w₀ hw₀ w₁ hw₁ h01 hw₀q₁ h
    have hw₁q₁ : G.Adj w₁ q₁ := (hdisp w₁ hw₁).resolve_right hw₁q₂
    intro w hw
    have hnot_q₂ : ¬ G.Adj w q₂ := by
      by_cases hww₀ : w = w₀
      · subst hww₀
        exact fun h => hcross w₁ hw₁ w hw₀ h01.symm hw₁q₁ h
      · exact fun h => hcross w₀ hw₀ w hw (Ne.symm hww₀) hw₀q₁ h
    have hq₁ : G.Adj w q₁ := (hdisp w hw).resolve_right hnot_q₂
    refine ⟨hq₁, ?_⟩
    ext z
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hadj, hz | hz⟩ <;> rcases hqr_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hz
      · exact absurd (hz ▸ hadj) hnot_q₂
      · exact absurd (hz ▸ hadj) hnot_q₂
      · exact hz
    · rintro rfl
      refine ⟨hq₁, ?_⟩
      rcases hqr_cases with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hNu' : 2 ≤ (H.neighborFinset u ∩ I₀).card := hNu
  obtain ⟨w₀, hw₀, w₁, hw₁, h01⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (H.neighborFinset u ∩ I₀).card)
  rcases hw_qr w₀ hw₀ with hw₀q | hw₀r
  · exact ⟨q, Or.inl rfl, hfixed (Or.inl ⟨rfl, rfl⟩) hw_qr hno_cross hw₀ hw₁ h01 hw₀q⟩
  · exact ⟨r, Or.inr rfl, hfixed (Or.inr ⟨rfl, rfl⟩)
      (fun w hw => (hw_qr w hw).symm)
      (fun a ha b hb hab har hbq => hno_cross b hb a ha hab.symm hbq har)
      hw₀ hw₁ h01 hw₀r⟩

/-- **Lemma B4 (`PROOF_1B_D10.md` §3.2, Claim C):** `U_{≥2}` is a clique in `G[U]`. -/
lemma u4_k3_claimC_Uge2_clique {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S) (hC6 : IsC6Free G)
    {U C₀ : Finset V} (hdisj : Disjoint U C₀)
    {p q r : V} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hC₀ : C₀ = {p, q, r})
    (hpqH : (edgeInducedGraph G S hS.1).Adj p q)
    (hqrH : (edgeInducedGraph G S hS.1).Adj q r)
    (hrpH : (edgeInducedGraph G S hS.1).Adj r p)
    {u v : V}
    (hu : u ∈ U.filter fun x => 2 ≤ ((edgeInducedGraph G S hS.1).neighborFinset x ∩ ((Finset.univ \ U) \ C₀)).card)
    (hv : v ∈ U.filter fun x => 2 ≤ ((edgeInducedGraph G S hS.1).neighborFinset x ∩ ((Finset.univ \ U) \ C₀)).card)
    (huv : u ≠ v) :
    G.Adj u v := by
  let H := edgeInducedGraph G S hS.1
  let I₀ := (Finset.univ \ U) \ C₀
  have hH_le : H ≤ G := edgeInducedGraph_le G S hS.1
  have huU : u ∈ U := (Finset.mem_filter.mp hu).1
  have hNu : 2 ≤ (H.neighborFinset u ∩ I₀).card := (Finset.mem_filter.mp hu).2
  have hvU : v ∈ U := (Finset.mem_filter.mp hv).1
  have hNv : 2 ≤ (H.neighborFinset v ∩ I₀).card := (Finset.mem_filter.mp hv).2
  by_contra hnadj
  have hdisjI₀ : Disjoint U I₀ :=
    Finset.disjoint_left.mpr fun z hzU hzI => (mem_I₀_parts hzI).1 hzU
  have hstep5 := (step5_bipartite_C6_common_nbrs hS hC6 hdisjI₀ huU hvU huv hnadj).2
  change min (H.neighborFinset u ∩ I₀).card (H.neighborFinset v ∩ I₀).card ≤
    ((G.neighborFinset u ∩ I₀) ∩ (G.neighborFinset v ∩ I₀)).card + 1 at hstep5
  obtain ⟨x, hx⟩ := Finset.card_pos.mp
    (by omega : 0 < ((G.neighborFinset u ∩ I₀) ∩ (G.neighborFinset v ∩ I₀)).card)
  have hx_u : G.Adj u x := (G.mem_neighborFinset u x).mp
    (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1
  have hx_v : G.Adj v x := (G.mem_neighborFinset v x).mp
    (Finset.mem_inter.mp (Finset.mem_inter.mp hx).2).1
  have hxI : x ∈ I₀ := (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).2
  have ⟨hxU, hxC⟩ := mem_I₀_parts hxI
  have hCu_ne := u4_k3_claimA_nonempty_C0_nbr hS hC6 hdisj hpq hpr hqr hC₀ hpqH hqrH hrpH huU hNu
  have hCv_ne := u4_k3_claimA_nonempty_C0_nbr hS hC6 hdisj hpq hpr hqr hC₀ hpqH hqrH hrpH hvU hNv
  rcases union_ge_two_or_common_singleton hCu_ne hCv_ne with
    ⟨p', hp', q', hq', hp'q'⟩ | ⟨p', hp'u, hp'v, _, hCv_eq⟩
  · have hp'C : p' ∈ C₀ := (Finset.mem_inter.mp hp').2
    have hq'C : q' ∈ C₀ := (Finset.mem_inter.mp hq').2
    have hup' : G.Adj u p' := (G.mem_neighborFinset u p').mp (Finset.mem_inter.mp hp').1
    have hvq' : G.Adj v q' := (G.mem_neighborFinset v q').mp (Finset.mem_inter.mp hq').1
    obtain ⟨r', hr'C, hr'p', hr'q'⟩ := exists_third_in_k3 hpq hpr hqr hC₀ hp'C hq'C hp'q'
    have hp'r'_adj : G.Adj p' r' := (k3_adj_of_ne hS hC₀ hpqH hqrH hrpH hp'C hr'C hr'p'.symm).2
    have hr'q'_adj : G.Adj r' q' := (k3_adj_of_ne hS hC₀ hpqH hqrH hrpH hr'C hq'C hr'q').2
    exact false_of_six_cycle hC6 u p' r' q' v x
      (ne_of_mem_disj hdisj huU hp'C) (ne_of_mem_disj hdisj huU hr'C)
      (ne_of_mem_disj hdisj huU hq'C) huv (fun h => hxU (h ▸ huU))
      hr'p'.symm hp'q' (ne_of_mem_disj hdisj hvU hp'C).symm (fun h => hxC (h ▸ hp'C))
      hr'q' (ne_of_mem_disj hdisj hvU hr'C).symm (fun h => hxC (h ▸ hr'C))
      (ne_of_mem_disj hdisj hvU hq'C).symm (fun h => hxC (h ▸ hq'C))
      (fun h => hxU (h ▸ hvU))
      hup' hp'r'_adj hr'q'_adj hvq'.symm hx_v hx_u.symm
  · have hp'C : p' ∈ C₀ := (Finset.mem_inter.mp hp'v).2
    have hup' : G.Adj u p' := (G.mem_neighborFinset u p').mp (Finset.mem_inter.mp hp'u).1
    obtain ⟨q', r', hp'q', hp'r', hq'r', hC₀', hp'q'H, hq'r'H, hr'p'H⟩ :=
      k3_reorder_from_mem hS hpq hpr hqr hC₀ hpqH hqrH hrpH hp'C
    obtain ⟨qv, hqv_mem, hqv_spec⟩ :=
      u4_k3_claimB_unique_C0_nbr hS hC6 hdisj hp'q' hp'r' hq'r' hC₀' hp'q'H hq'r'H hr'p'H
        hvU hNv hCv_eq
    have hqvC : qv ∈ C₀ := by
      rw [hC₀']
      rcases hqv_mem with rfl | rfl <;> simp
    have hqv_ne_p' : qv ≠ p' := by
      rcases hqv_mem with rfl | rfl
      · exact hp'q'.symm
      · exact hp'r'.symm
    have hy_card : 0 < ((H.neighborFinset v ∩ I₀).erase x).card := by
      by_cases hmem : x ∈ H.neighborFinset v ∩ I₀
      · rw [Finset.card_erase_of_mem hmem]; omega
      · rw [Finset.erase_eq_of_notMem hmem]; omega
    obtain ⟨y, hy_er⟩ := Finset.card_pos.mp hy_card
    have hyx : y ≠ x := (Finset.mem_erase.mp hy_er).1
    have hy : y ∈ H.neighborFinset v ∩ I₀ := (Finset.mem_erase.mp hy_er).2
    have ⟨hyU, hyC⟩ := mem_I₀_parts (Finset.mem_inter.mp hy).2
    have hvy : G.Adj v y := hH_le ((H.mem_neighborFinset v y).mp (Finset.mem_inter.mp hy).1)
    have hyqv : G.Adj y qv := (hqv_spec y hy).1
    have hqvp' : G.Adj qv p' := (k3_adj_of_ne hS hC₀ hpqH hqrH hrpH hqvC hp'C hqv_ne_p').2
    exact false_of_six_cycle hC6 u x v y qv p'
      (fun h => hxU (h ▸ huU)) huv (fun h => hyU (h ▸ huU))
      (ne_of_mem_disj hdisj huU hqvC) (ne_of_mem_disj hdisj huU hp'C)
      (fun h => hxU (h ▸ hvU)) hyx.symm (fun h => hxC (h ▸ hqvC)) (fun h => hxC (h ▸ hp'C))
      (fun h => hyU (h ▸ hvU)) (ne_of_mem_disj hdisj hvU hqvC) (ne_of_mem_disj hdisj hvU hp'C)
      (fun h => hyC (h ▸ hqvC)) (fun h => hyC (h ▸ hp'C))
      hqv_ne_p'
      hx_u hx_v.symm hvy hyqv hqvp' hup'.symm

/-- **Lemma B5 (`PROOF_1B_D10.md` §3.2, Claim D1):** Distinct `u₁, u₂ ∈ U_{≥2}` have distinct `C₀`-neighbors. -/
lemma u4_k3_claimD_pair_distinct_C0_nbrs {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S) (hC6 : IsC6Free G)
    {U C₀ : Finset V} (hdisj : Disjoint U C₀)
    {p q r : V} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hC₀ : C₀ = {p, q, r})
    (hpqH : (edgeInducedGraph G S hS.1).Adj p q)
    (hqrH : (edgeInducedGraph G S hS.1).Adj q r)
    (hrpH : (edgeInducedGraph G S hS.1).Adj r p)
    {u₁ u₂ : V}
    (hu₁ : u₁ ∈ U.filter fun x => 2 ≤ ((edgeInducedGraph G S hS.1).neighborFinset x ∩ ((Finset.univ \ U) \ C₀)).card)
    (hu₂ : u₂ ∈ U.filter fun x => 2 ≤ ((edgeInducedGraph G S hS.1).neighborFinset x ∩ ((Finset.univ \ U) \ C₀)).card)
    (h12 : u₁ ≠ u₂) :
    ∃ p' ∈ G.neighborFinset u₁ ∩ C₀, ∃ q' ∈ G.neighborFinset u₂ ∩ C₀, p' ≠ q' := by
  let H := edgeInducedGraph G S hS.1
  let I₀ := (Finset.univ \ U) \ C₀
  have hH_le : H ≤ G := edgeInducedGraph_le G S hS.1
  have hu₁U : u₁ ∈ U := (Finset.mem_filter.mp hu₁).1
  have hNu₁ : 2 ≤ (H.neighborFinset u₁ ∩ I₀).card := (Finset.mem_filter.mp hu₁).2
  have hu₂U : u₂ ∈ U := (Finset.mem_filter.mp hu₂).1
  have hNu₂ : 2 ≤ (H.neighborFinset u₂ ∩ I₀).card := (Finset.mem_filter.mp hu₂).2
  have hCu₁ := u4_k3_claimA_nonempty_C0_nbr hS hC6 hdisj hpq hpr hqr hC₀ hpqH hqrH hrpH hu₁U hNu₁
  have hCu₂ := u4_k3_claimA_nonempty_C0_nbr hS hC6 hdisj hpq hpr hqr hC₀ hpqH hqrH hrpH hu₂U hNu₂
  rcases union_ge_two_or_common_singleton hCu₁ hCu₂ with
    ⟨p', hp', q', hq', hp'q'⟩ | ⟨p', hp'1, hp'2, hC1_eq, hC2_eq⟩
  · exact ⟨p', hp', q', hq', hp'q'⟩
  · exfalso
    have hp'C : p' ∈ C₀ := (Finset.mem_inter.mp hp'1).2
    have hu₁p' : G.Adj u₁ p' := (G.mem_neighborFinset u₁ p').mp (Finset.mem_inter.mp hp'1).1
    have hu₂p' : G.Adj u₂ p' := (G.mem_neighborFinset u₂ p').mp (Finset.mem_inter.mp hp'2).1
    obtain ⟨q', r', hp'q', hp'r', hq'r', hC₀', hp'q'H, hq'r'H, hr'p'H⟩ :=
      k3_reorder_from_mem hS hpq hpr hqr hC₀ hpqH hqrH hrpH hp'C
    obtain ⟨q₁, hq1_mem, hq1_spec⟩ :=
      u4_k3_claimB_unique_C0_nbr hS hC6 hdisj hp'q' hp'r' hq'r' hC₀' hp'q'H hq'r'H hr'p'H
        hu₁U hNu₁ hC1_eq
    obtain ⟨q₂, hq2_mem, hq2_spec⟩ :=
      u4_k3_claimB_unique_C0_nbr hS hC6 hdisj hp'q' hp'r' hq'r' hC₀' hp'q'H hq'r'H hr'p'H
        hu₂U hNu₂ hC2_eq
    have hq1C : q₁ ∈ C₀ := by rw [hC₀']; rcases hq1_mem with rfl | rfl <;> simp
    have hq2C : q₂ ∈ C₀ := by rw [hC₀']; rcases hq2_mem with rfl | rfl <;> simp
    have hq1_ne_p' : q₁ ≠ p' := by rcases hq1_mem with rfl | rfl <;> [exact hp'q'.symm; exact hp'r'.symm]
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset u₁ ∩ I₀).card)
    have hy_card : 0 < ((H.neighborFinset u₂ ∩ I₀).erase x).card := by
      by_cases hmem : x ∈ H.neighborFinset u₂ ∩ I₀
      · rw [Finset.card_erase_of_mem hmem]; omega
      · rw [Finset.erase_eq_of_notMem hmem]; omega
    obtain ⟨y, hy_er⟩ := Finset.card_pos.mp hy_card
    have hyx : y ≠ x := (Finset.mem_erase.mp hy_er).1
    have hy : y ∈ H.neighborFinset u₂ ∩ I₀ := (Finset.mem_erase.mp hy_er).2
    have ⟨hxU, hxC⟩ := mem_I₀_parts (Finset.mem_inter.mp hx).2
    have ⟨hyU, hyC⟩ := mem_I₀_parts (Finset.mem_inter.mp hy).2
    have hu₁x : G.Adj u₁ x := hH_le ((H.mem_neighborFinset u₁ x).mp (Finset.mem_inter.mp hx).1)
    have hu₂y : G.Adj u₂ y := hH_le ((H.mem_neighborFinset u₂ y).mp (Finset.mem_inter.mp hy).1)
    have hxq₁ : G.Adj x q₁ := (hq1_spec x hx).1
    have hyq₂ : G.Adj y q₂ := (hq2_spec y hy).1
    by_cases hq12 : q₁ = q₂
    · exact false_of_six_cycle hC6 u₁ p' u₂ y q₁ x
        (ne_of_mem_disj hdisj hu₁U hp'C) h12 (fun h => hyU (h ▸ hu₁U))
        (ne_of_mem_disj hdisj hu₁U hq1C) (fun h => hxU (h ▸ hu₁U))
        (ne_of_mem_disj hdisj hu₂U hp'C).symm (fun h => hyC (h ▸ hp'C))
        hq1_ne_p'.symm (fun h => hxC (h ▸ hp'C))
        (fun h => hyU (h ▸ hu₂U)) (ne_of_mem_disj hdisj hu₂U hq1C) (fun h => hxU (h ▸ hu₂U))
        (fun h => hyC (h ▸ hq1C)) hyx
        (fun h => hxC (h.symm ▸ hq1C))
        hu₁p' hu₂p'.symm hu₂y (hq12 ▸ hyq₂) hxq₁.symm hu₁x.symm
    · have hu12_adj : G.Adj u₁ u₂ :=
        u4_k3_claimC_Uge2_clique hS hC6 hdisj hpq hpr hqr hC₀ hpqH hqrH hrpH hu₁ hu₂ h12
      have hq1q2_adj : G.Adj q₁ q₂ :=
        (k3_adj_of_ne hS hC₀ hpqH hqrH hrpH hq1C hq2C hq12).2
      exact false_of_six_cycle hC6 u₁ x q₁ q₂ y u₂
        (fun h => hxU (h ▸ hu₁U)) (ne_of_mem_disj hdisj hu₁U hq1C)
        (ne_of_mem_disj hdisj hu₁U hq2C) (fun h => hyU (h ▸ hu₁U)) h12
        (fun h => hxC (h ▸ hq1C)) (fun h => hxC (h ▸ hq2C)) hyx.symm (fun h => hxU (h ▸ hu₂U))
        hq12 (fun h => hyC (h.symm ▸ hq1C)) (ne_of_mem_disj hdisj hu₂U hq1C).symm
        (fun h => hyC (h.symm ▸ hq2C)) (ne_of_mem_disj hdisj hu₂U hq2C).symm
        (fun h => hyU (h ▸ hu₂U))
        hu₁x hxq₁ hq1q2_adj hyq₂.symm hu₂y.symm hu12_adj.symm

/-- **Lemma B6 (`PROOF_1B_D10.md` §3.2, Claims D2 & D3):** `|U_{≥2}| ≤ 2` and when `|U_{≥2}| = 2`,
    every `w ∈ U \ U_{≥2}` sees at most 2 vertices of `C₀`. -/
lemma u4_k3_claimD_card_le_two_and_other_le_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S) (hC6 : IsC6Free G)
    {U C₀ : Finset V} (hdisj : Disjoint U C₀)
    {p q r : V} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hC₀ : C₀ = {p, q, r})
    (hpqH : (edgeInducedGraph G S hS.1).Adj p q)
    (hqrH : (edgeInducedGraph G S hS.1).Adj q r)
    (hrpH : (edgeInducedGraph G S hS.1).Adj r p) :
    let I₀ := (Finset.univ \ U) \ C₀
    let Uge2 := U.filter fun x => 2 ≤ ((edgeInducedGraph G S hS.1).neighborFinset x ∩ I₀).card
    Uge2.card ≤ 2 ∧
    (Uge2.card = 2 → ∀ w ∈ U \ Uge2, (G.neighborFinset w ∩ C₀).card ≤ 2) := by
  intro I₀ Uge2
  have hC₀_card : C₀.card = 3 := by
    rw [hC₀, Finset.card_insert_of_notMem (by simp [hpq, hpr]),
      Finset.card_insert_of_notMem (by simp [hqr]), Finset.card_singleton]
  constructor
  · by_contra hgt
    obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, h12, h13, h23⟩ :=
      Finset.two_lt_card.mp (by omega : 2 < Uge2.card)
    have hu₁U : u₁ ∈ U := (Finset.mem_filter.mp hu₁).1
    have hu₂U : u₂ ∈ U := (Finset.mem_filter.mp hu₂).1
    have hu₃U : u₃ ∈ U := (Finset.mem_filter.mp hu₃).1
    obtain ⟨p', hp', q', hq', hp'q'⟩ :=
      u4_k3_claimD_pair_distinct_C0_nbrs hS hC6 hdisj hpq hpr hqr hC₀ hpqH hqrH hrpH hu₁ hu₂ h12
    have hp'C : p' ∈ C₀ := (Finset.mem_inter.mp hp').2
    have hq'C : q' ∈ C₀ := (Finset.mem_inter.mp hq').2
    have hu₁p' : G.Adj u₁ p' := (G.mem_neighborFinset u₁ p').mp (Finset.mem_inter.mp hp').1
    have hu₂q' : G.Adj u₂ q' := (G.mem_neighborFinset u₂ q').mp (Finset.mem_inter.mp hq').1
    obtain ⟨r', hr'C, hr'p', hr'q'⟩ := exists_third_in_k3 hpq hpr hqr hC₀ hp'C hq'C hp'q'
    have hp'r'_adj : G.Adj p' r' := (k3_adj_of_ne hS hC₀ hpqH hqrH hrpH hp'C hr'C hr'p'.symm).2
    have hr'q'_adj : G.Adj r' q' := (k3_adj_of_ne hS hC₀ hpqH hqrH hrpH hr'C hq'C hr'q').2
    have hu₂u₃ : G.Adj u₂ u₃ :=
      u4_k3_claimC_Uge2_clique hS hC6 hdisj hpq hpr hqr hC₀ hpqH hqrH hrpH hu₂ hu₃ h23
    have hu₃u₁ : G.Adj u₃ u₁ :=
      u4_k3_claimC_Uge2_clique hS hC6 hdisj hpq hpr hqr hC₀ hpqH hqrH hrpH hu₃ hu₁ h13.symm
    exact false_of_six_cycle hC6 u₁ p' r' q' u₂ u₃
      (ne_of_mem_disj hdisj hu₁U hp'C) (ne_of_mem_disj hdisj hu₁U hr'C)
      (ne_of_mem_disj hdisj hu₁U hq'C) h12 h13
      hr'p'.symm hp'q' (ne_of_mem_disj hdisj hu₂U hp'C).symm (ne_of_mem_disj hdisj hu₃U hp'C).symm
      hr'q' (ne_of_mem_disj hdisj hu₂U hr'C).symm (ne_of_mem_disj hdisj hu₃U hr'C).symm
      (ne_of_mem_disj hdisj hu₂U hq'C).symm (ne_of_mem_disj hdisj hu₃U hq'C).symm
      h23
      hu₁p' hp'r'_adj hr'q'_adj hu₂q'.symm hu₂u₃ hu₃u₁
  · intro h2 w hw
    have hwU : w ∈ U := (Finset.mem_sdiff.mp hw).1
    have hw_not : w ∉ Uge2 := (Finset.mem_sdiff.mp hw).2
    obtain ⟨u₁, u₂, h12, hUge2_eq⟩ := Finset.card_eq_two.mp h2
    have hu₁ : u₁ ∈ Uge2 := by rw [hUge2_eq]; simp
    have hu₂ : u₂ ∈ Uge2 := by rw [hUge2_eq]; simp
    have hu₁U : u₁ ∈ U := (Finset.mem_filter.mp hu₁).1
    have hu₂U : u₂ ∈ U := (Finset.mem_filter.mp hu₂).1
    have hwu₁ : w ≠ u₁ := fun h => hw_not (h ▸ hu₁)
    have hwu₂ : w ≠ u₂ := fun h => hw_not (h ▸ hu₂)
    by_contra hgt
    have hCw_eq : G.neighborFinset w ∩ C₀ = C₀ :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    obtain ⟨p', hp', q', hq', hp'q'⟩ :=
      u4_k3_claimD_pair_distinct_C0_nbrs hS hC6 hdisj hpq hpr hqr hC₀ hpqH hqrH hrpH hu₁ hu₂ h12
    have hp'C : p' ∈ C₀ := (Finset.mem_inter.mp hp').2
    have hq'C : q' ∈ C₀ := (Finset.mem_inter.mp hq').2
    have hu₁p' : G.Adj u₁ p' := (G.mem_neighborFinset u₁ p').mp (Finset.mem_inter.mp hp').1
    have hu₂q' : G.Adj u₂ q' := (G.mem_neighborFinset u₂ q').mp (Finset.mem_inter.mp hq').1
    obtain ⟨r', hr'C, hr'p', hr'q'⟩ := exists_third_in_k3 hpq hpr hqr hC₀ hp'C hq'C hp'q'
    have hwq' : G.Adj w q' := by
      have hm : q' ∈ G.neighborFinset w ∩ C₀ := hCw_eq.symm ▸ hq'C
      exact (G.mem_neighborFinset w q').mp (Finset.mem_inter.mp hm).1
    have hwr' : G.Adj w r' := by
      have hm : r' ∈ G.neighborFinset w ∩ C₀ := hCw_eq.symm ▸ hr'C
      exact (G.mem_neighborFinset w r').mp (Finset.mem_inter.mp hm).1
    have hr'p'_adj : G.Adj r' p' := (k3_adj_of_ne hS hC₀ hpqH hqrH hrpH hr'C hp'C hr'p').2
    have hu₁u₂ : G.Adj u₁ u₂ :=
      u4_k3_claimC_Uge2_clique hS hC6 hdisj hpq hpr hqr hC₀ hpqH hqrH hrpH hu₁ hu₂ h12
    exact false_of_six_cycle hC6 u₁ u₂ q' w r' p'
      h12 (ne_of_mem_disj hdisj hu₁U hq'C) hwu₁.symm
      (ne_of_mem_disj hdisj hu₁U hr'C) (ne_of_mem_disj hdisj hu₁U hp'C)
      (ne_of_mem_disj hdisj hu₂U hq'C) hwu₂.symm
      (ne_of_mem_disj hdisj hu₂U hr'C) (ne_of_mem_disj hdisj hu₂U hp'C)
      (ne_of_mem_disj hdisj hwU hq'C).symm hr'q'.symm hp'q'.symm
      (ne_of_mem_disj hdisj hwU hr'C) (ne_of_mem_disj hdisj hwU hp'C)
      hr'p'
      hu₁u₂ hu₂q' hwq'.symm hwr' hr'p'_adj hu₁p'.symm

/-! ### Theorem B7: Exact Non-Double-Counted Edge Bound (Lemma P10-B, Valid for ALL `Δ ≥ 7`) -/

/-- **Theorem B7 (`PROOF_1B_D10.md` §3.3, Lemma P10-B):**
    When `|U| = 4`, `H[C₀] ≅ K₃`, and `E(H - U) = E(H[C₀])`, `|S| ≤ max(2Δ+10, Δ+18, 25) ≤ 5Δ - 10`
    for ALL `7 ≤ Δ`. Counts `E(H[W])` ONCE (`≤ W.card.choose 2`), never double-counted. -/
theorem case_U_eq_4_k3_killer {V : Type*} [Fintype V] {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : 7 ≤ Δ) (hdeg : ∀ v : V, G.degree v ≤ Δ) (hC6 : IsC6Free G)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U C₀ : Finset V} (hU : U.card = 4) (hdisj : Disjoint U C₀)
    {p q r : V} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hC₀ : C₀ = {p, q, r})
    (hpqH : (edgeInducedGraph G S hS.1).Adj p q)
    (hqrH : (edgeInducedGraph G S hS.1).Adj q r)
    (hrpH : (edgeInducedGraph G S hS.1).Adj r p)
    (hdel_mem : ∀ x y : V, x ∉ U → y ∉ U → (edgeInducedGraph G S hS.1).Adj x y → x ∈ C₀ ∧ y ∈ C₀) :
    S.card ≤ 5 * Δ - 10 := by
  let H := edgeInducedGraph G S hS.1
  let I₀ := (Finset.univ \ U) \ C₀
  let Uge2 := U.filter fun x => 2 ≤ (H.neighborFinset x ∩ I₀).card
  let W := U \ Uge2
  have hH_le : H ≤ G := edgeInducedGraph_le G S hS.1
  have hS_eq : S.card = H.edgeFinset.card :=
    congrArg Finset.card (edgeInducedGraph_edgeFinset G S hS.1).symm
  have hU_split : W.card + Uge2.card = 4 := by
    have h := Finset.card_sdiff_add_card_eq_card
      (Finset.filter_subset (fun x => 2 ≤ (H.neighborFinset x ∩ I₀).card) U)
    rw [hU] at h
    exact h
  let E₁ := H.edgeFinset.filter fun e => ∃ u ∈ Uge2, u ∈ e
  let E₂ := H.edgeFinset.filter fun e => ∀ x ∈ e, x ∈ W
  let E₃ := H.edgeFinset.filter fun e => (∃ w ∈ W, w ∈ e) ∧ (∃ z ∈ C₀, z ∈ e)
  let E₄ := H.edgeFinset.filter fun e => (∃ w ∈ W, w ∈ e) ∧ (∃ z ∈ I₀, z ∈ e)
  let E₅ := H.edgeFinset.filter fun e => ∀ x ∈ e, x ∈ C₀
  have hcover : H.edgeFinset ⊆ E₁ ∪ (E₂ ∪ (E₃ ∪ (E₄ ∪ E₅))) := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : H.Adj x y := H.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
      have hx_mem : x ∈ s(x, y) := Sym2.mem_mk_left x y
      have hy_mem : y ∈ s(x, y) := Sym2.mem_mk_right x y
      by_cases hx2 : x ∈ Uge2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, x, hx2, hx_mem⟩)
      · by_cases hy2 : y ∈ Uge2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, y, hy2, hy_mem⟩)
        · refine Finset.mem_union_right _ ?_
          by_cases hxU : x ∈ U <;> by_cases hyU : y ∈ U
          · have hxW : x ∈ W := Finset.mem_sdiff.mpr ⟨hxU, hx2⟩
            have hyW : y ∈ W := Finset.mem_sdiff.mpr ⟨hyU, hy2⟩
            refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, fun z hz => ?_⟩)
            rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
          · refine Finset.mem_union_right _ ?_
            have hxW : x ∈ W := Finset.mem_sdiff.mpr ⟨hxU, hx2⟩
            by_cases hyC : y ∈ C₀
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, ⟨x, hxW, hx_mem⟩, ⟨y, hyC, hy_mem⟩⟩)
            · have hyI : y ∈ I₀ := Finset.mem_sdiff.mpr
                ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyU⟩, hyC⟩
              exact Finset.mem_union_right _ (Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨he, ⟨x, hxW, hx_mem⟩, ⟨y, hyI, hy_mem⟩⟩))
          · refine Finset.mem_union_right _ ?_
            have hyW : y ∈ W := Finset.mem_sdiff.mpr ⟨hyU, hy2⟩
            by_cases hxC : x ∈ C₀
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, ⟨y, hyW, hy_mem⟩, ⟨x, hxC, hx_mem⟩⟩)
            · have hxI : x ∈ I₀ := Finset.mem_sdiff.mpr
                ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxU⟩, hxC⟩
              exact Finset.mem_union_right _ (Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨he, ⟨y, hyW, hy_mem⟩, ⟨x, hxI, hx_mem⟩⟩))
          · obtain ⟨hxC, hyC⟩ := hdel_mem x y hxU hyU hadj
            refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨he, fun z hz => ?_⟩)))
            rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
  have hS_le_sum : S.card ≤ E₁.card + E₂.card + E₃.card + E₄.card + E₅.card := by
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le E₁ (E₂ ∪ (E₃ ∪ (E₄ ∪ E₅)))
    have h3 := Finset.card_union_le E₂ (E₃ ∪ (E₄ ∪ E₅))
    have h4 := Finset.card_union_le E₃ (E₄ ∪ E₅)
    have h5 := Finset.card_union_le E₄ E₅
    omega
  have hE1_le : E₁.card ≤ Uge2.card * Δ := by
    have h1 := card_edge_filter_incident_le H Uge2
    have h2 : (∑ u ∈ Uge2, H.degree u) ≤ Uge2.card * Δ := by
      calc
        ∑ u ∈ Uge2, H.degree u
            ≤ ∑ _u ∈ Uge2, Δ :=
          Finset.sum_le_sum fun u _ => (edgeInducedGraph_degree_le G S hS.1 u).trans (hdeg u)
        _ = Uge2.card * Δ := Finset.sum_const_nat (fun _ _ => rfl)
    exact h1.trans h2
  have hE2_le : E₂.card ≤ W.card.choose 2 := by
    have hsub : E₂ ⊆ (H.induce (W : Set V)).edgeFinset.image (Sym2.map Subtype.val) := by
      intro e he
      obtain ⟨heH, hW⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with
      | _ x y =>
        have hadj : H.Adj x y := H.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp heH)
        have hxW : x ∈ W := hW x (Sym2.mem_mk_left x y)
        have hyW : y ∈ W := hW y (Sym2.mem_mk_right x y)
        refine Finset.mem_image.mpr ⟨s(⟨x, hxW⟩, ⟨y, hyW⟩), ?_, rfl⟩
        simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj]
          using hadj
    have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
    have h2 := SimpleGraph.card_edgeFinset_le_card_choose_two (G := H.induce (W : Set V))
    have hcard_coe : Fintype.card (W : Set V) = W.card := Fintype.card_coe W
    rw [hcard_coe] at h2
    exact h1.trans h2
  have hW_disj_C₀ : Disjoint W C₀ := Finset.disjoint_of_subset_left Finset.sdiff_subset hdisj
  have hW_disj_I₀ : Disjoint W I₀ :=
    Finset.disjoint_left.mpr fun z hzW hzI =>
      (mem_I₀_parts hzI).1 (Finset.mem_sdiff.mp hzW).1
  have hE3_le : E₃.card ≤ ∑ w ∈ W, (H.neighborFinset w ∩ C₀).card :=
    card_edge_filter_between_le H hW_disj_C₀
  have hE4_le : E₄.card ≤ W.card := by
    have h1 := card_edge_filter_between_le H hW_disj_I₀
    have h2 : (∑ w ∈ W, (H.neighborFinset w ∩ I₀).card) ≤ W.card := by
      calc
        ∑ w ∈ W, (H.neighborFinset w ∩ I₀).card ≤ ∑ _w ∈ W, 1 := by
          refine Finset.sum_le_sum fun w hw => ?_
          have hwU : w ∈ U := (Finset.mem_sdiff.mp hw).1
          have hw_not : w ∉ Uge2 := (Finset.mem_sdiff.mp hw).2
          by_contra hgt
          exact hw_not (Finset.mem_filter.mpr ⟨hwU, by omega⟩)
        _ = W.card := by rw [Finset.sum_const_nat (fun _ _ => rfl), mul_one]
    exact h1.trans h2
  have hE5_le : E₅.card ≤ 3 := by
    have hsub : E₅ ⊆ ({s(p, q), s(q, r), s(r, p)} : Finset (Sym2 V)) := by
      intro e he
      obtain ⟨heH, hC⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with
      | _ x y =>
        have hadj : H.Adj x y := H.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp heH)
        have hne : x ≠ y := H.ne_of_adj hadj
        have hx : x ∈ ({p, q, r} : Finset V) := hC₀ ▸ hC x (Sym2.mem_mk_left x y)
        have hy : y ∈ ({p, q, r} : Finset V) := hC₀ ▸ hC y (Sym2.mem_mk_right x y)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hne
        · left; rfl
        · right; right; exact Sym2.eq_swap
        · left; exact Sym2.eq_swap
        · exact absurd rfl hne
        · right; left; rfl
        · right; right; rfl
        · right; left; exact Sym2.eq_swap
        · exact absurd rfl hne
    have h3 : ({s(p, q), s(q, r), s(r, p)} : Finset (Sym2 V)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    exact (Finset.card_le_card hsub).trans h3
  have hC₀_card : C₀.card = 3 := by
    rw [hC₀, Finset.card_insert_of_notMem (by simp [hpq, hpr]),
      Finset.card_insert_of_notMem (by simp [hqr]), Finset.card_singleton]
  have hE3_triv : ∀ w : V, (H.neighborFinset w ∩ C₀).card ≤ 3 := fun w =>
    (Finset.card_le_card Finset.inter_subset_right).trans (le_of_eq hC₀_card)
  obtain ⟨hD2, hD3⟩ :=
    u4_k3_claimD_card_le_two_and_other_le_two hS hC6 hdisj hpq hpr hqr hC₀ hpqH hqrH hrpH
  change Uge2.card ≤ 2 at hD2
  change Uge2.card = 2 → ∀ w ∈ W, (G.neighborFinset w ∩ C₀).card ≤ 2 at hD3
  rcases (by omega : Uge2.card = 0 ∨ Uge2.card = 1 ∨ Uge2.card = 2) with h0 | h1 | h2
  · have hW4 : W.card = 4 := by omega
    have hch : W.card.choose 2 = 6 := by rw [hW4]; decide
    have hE3_bound : E₃.card ≤ 12 := by
      calc
        E₃.card ≤ ∑ _w ∈ W, 3 := hE3_le.trans (Finset.sum_le_sum fun w _ => hE3_triv w)
        _ = W.card * 3 := Finset.sum_const_nat (fun _ _ => rfl)
        _ = 12 := by rw [hW4]
    rw [h0, zero_mul] at hE1_le
    rw [hch] at hE2_le
    omega
  · have hW3 : W.card = 3 := by omega
    have hch : W.card.choose 2 = 3 := by rw [hW3]; decide
    have hE3_bound : E₃.card ≤ 9 := by
      calc
        E₃.card ≤ ∑ _w ∈ W, 3 := hE3_le.trans (Finset.sum_le_sum fun w _ => hE3_triv w)
        _ = W.card * 3 := Finset.sum_const_nat (fun _ _ => rfl)
        _ = 9 := by rw [hW3]
    rw [h1, one_mul] at hE1_le
    rw [hch] at hE2_le
    omega
  · have hW2 : W.card = 2 := by omega
    have hch : W.card.choose 2 = 1 := by rw [hW2]; decide
    have hE3_bound : E₃.card ≤ 4 := by
      calc
        E₃.card ≤ ∑ _w ∈ W, 2 := by
          refine hE3_le.trans (Finset.sum_le_sum fun w hw => ?_)
          have hsub : H.neighborFinset w ∩ C₀ ⊆ G.neighborFinset w ∩ C₀ := by
            intro z hz
            obtain ⟨hzH, hzC⟩ := Finset.mem_inter.mp hz
            exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w z).mpr (hH_le ((H.mem_neighborFinset w z).mp hzH)), hzC⟩
          exact (Finset.card_le_card hsub).trans (hD3 h2 w hw)
        _ = W.card * 2 := Finset.sum_const_nat (fun _ _ => rfl)
        _ = 4 := by rw [hW2]
    rw [h2] at hE1_le
    rw [hch] at hE2_le
    omega

end LD10
