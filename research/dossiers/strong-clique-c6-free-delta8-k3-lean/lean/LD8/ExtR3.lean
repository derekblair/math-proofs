/-
  `LD8/ExtR3.lean`: Barrier 3 (`P8-C`) `ExtR3` structural `P4`/`P5` criterion and
  `F₁`/`F₂` properties (`PROOF_1C_D8.md` §3, `MAJOR-1` split).
-/

import LD8.CommonP3u

namespace LD8

open scoped Classical
open SimpleGraph CCKP43 LD3

/-- A `P₄` path (`4` vertices, `3` edges) inside `C₀` from `a` to `b`. -/
def HasP4In {V : Type*} (G : SimpleGraph V) (C₀ : Finset V) (a b : V) : Prop :=
  a ∈ C₀ ∧ b ∈ C₀ ∧ ∃ w₁ ∈ C₀, ∃ w₂ ∈ C₀,
    a ≠ w₁ ∧ a ≠ w₂ ∧ a ≠ b ∧ w₁ ≠ w₂ ∧ w₁ ≠ b ∧ w₂ ≠ b ∧
    G.Adj a w₁ ∧ G.Adj w₁ w₂ ∧ G.Adj w₂ b

/-- A `P₅` path (`5` vertices, `4` edges) inside `C₀` from `a` to `b`. -/
def HasP5In {V : Type*} (G : SimpleGraph V) (C₀ : Finset V) (a b : V) : Prop :=
  a ∈ C₀ ∧ b ∈ C₀ ∧ ∃ w₁ ∈ C₀, ∃ w₂ ∈ C₀, ∃ w₃ ∈ C₀,
    a ≠ w₁ ∧ a ≠ w₂ ∧ a ≠ w₃ ∧ a ≠ b ∧
    w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₁ ≠ b ∧ w₂ ≠ w₃ ∧ w₂ ≠ b ∧ w₃ ≠ b ∧
    G.Adj a w₁ ∧ G.Adj w₁ w₂ ∧ G.Adj w₂ w₃ ∧ G.Adj w₃ b

lemma HasP4In.symm {V : Type*} {G : SimpleGraph V} {C₀ : Finset V} {a b : V}
    (h : HasP4In G C₀ a b) : HasP4In G C₀ b a := by
  rcases h with ⟨ha, hb, w₁, hw₁, w₂, hw₂, h1, h2, h3, h4, h5, h6, e1, e2, e3⟩
  exact ⟨hb, ha, w₂, hw₂, w₁, hw₁, h6.symm, h5.symm, h3.symm, h4.symm, h2.symm, h1.symm,
    e3.symm, e2.symm, e1.symm⟩

lemma HasP5In.symm {V : Type*} {G : SimpleGraph V} {C₀ : Finset V} {a b : V}
    (h : HasP5In G C₀ a b) : HasP5In G C₀ b a := by
  rcases h with ⟨ha, hb, w₁, hw₁, w₂, hw₂, w₃, hw₃, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    e1, e2, e3, e4⟩
  exact ⟨hb, ha, w₃, hw₃, w₂, hw₂, w₁, hw₁, h10.symm, h9.symm, h7.symm, h4.symm,
    h8.symm, h6.symm, h3.symm, h5.symm, h2.symm, h1.symm, e4.symm, e3.symm, e2.symm, e1.symm⟩

lemma HasP4In.mono {V : Type*} {F G : SimpleGraph V} (hFG : F ≤ G)
    {C₀ : Finset V} {a b : V} (h : HasP4In F C₀ a b) : HasP4In G C₀ a b := by
  rcases h with ⟨ha, hb, w₁, hw₁, w₂, hw₂, h1, h2, h3, h4, h5, h6, e1, e2, e3⟩
  exact ⟨ha, hb, w₁, hw₁, w₂, hw₂, h1, h2, h3, h4, h5, h6, hFG e1, hFG e2, hFG e3⟩

lemma HasP5In.mono {V : Type*} {F G : SimpleGraph V} (hFG : F ≤ G)
    {C₀ : Finset V} {a b : V} (h : HasP5In F C₀ a b) : HasP5In G C₀ a b := by
  rcases h with ⟨ha, hb, w₁, hw₁, w₂, hw₂, w₃, hw₃, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    e1, e2, e3, e4⟩
  exact ⟨ha, hb, w₁, hw₁, w₂, hw₂, w₃, hw₃, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    hFG e1, hFG e2, hFG e3, hFG e4⟩

/-- If `HasP5In G C₀ a b` and `z ∉ C₀`, `z` cannot be adjacent to both `a` and `b`. -/
lemma hasP5In_no_common_ext_nbr {V : Type*} {G : SimpleGraph V} (hC6 : IsC6Free G)
    {C₀ : Finset V} {a b z : V} (hz : z ∉ C₀) (hp5 : HasP5In G C₀ a b)
    (hza : G.Adj z a) (hzb : G.Adj z b) : False := by
  rcases hp5 with ⟨ha, hb, w₁, hw₁, w₂, hw₂, w₃, hw₃, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    e1, e2, e3, e4⟩
  exact false_of_six_cycle_ld8 hC6 z a w₁ w₂ w₃ b
    (fun h => hz (h ▸ ha)) (fun h => hz (h ▸ hw₁)) (fun h => hz (h ▸ hw₂))
    (fun h => hz (h ▸ hw₃)) (fun h => hz (h ▸ hb))
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hza e1 e2 e3 e4 hzb.symm

/-- If `HasP4In G C₀ a b` and `u, x ∉ C₀` with `u ≠ x`, `G.Adj u x`, `¬ (G.Adj u a ∧ G.Adj x b)`. -/
lemma hasP4In_no_ext_edge {V : Type*} {G : SimpleGraph V} (hC6 : IsC6Free G)
    {C₀ : Finset V} {a b u x : V} (hu : u ∉ C₀) (hx : x ∉ C₀) (hux : u ≠ x)
    (hp4 : HasP4In G C₀ a b) (he : G.Adj u x) (hua : G.Adj u a) (hxb : G.Adj x b) : False := by
  rcases hp4 with ⟨ha, hb, w₁, hw₁, w₂, hw₂, h1, h2, h3, h4, h5, h6, e1, e2, e3⟩
  exact false_of_six_cycle_ld8 hC6 u a w₁ w₂ b x
    (fun h => hu (h ▸ ha)) (fun h => hu (h ▸ hw₁)) (fun h => hu (h ▸ hw₂))
    (fun h => hu (h ▸ hb)) hux h1 h2 h3 (fun h => hx (h ▸ ha))
    h4 h5 (fun h => hx (h ▸ hw₁)) h6 (fun h => hx (h ▸ hw₂)) (fun h => hx (h ▸ hb))
    hua e1 e2 e3 hxb.symm he.symm

/-- `ExtR3Props H C₀`: structural properties of `H[C₀]` on a 5-vertex set `C₀` preventing any
    external `S`-edge `{u, x}` disjoint from `C₀` when `IsStrongCliqueSet G S`. -/
structure ExtR3Props {V : Type*} (H : SimpleGraph V) (C₀ : Finset V) : Prop where
  p5_on_triple : ∀ T ⊆ C₀, T.card = 3 → ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ HasP5In H C₀ x y
  no_two_cover : ∀ K ⊆ C₀, K.card ≤ 2 → ∃ u ∈ C₀, ∃ v ∈ C₀, H.Adj u v ∧ u ∉ K ∧ v ∉ K
  p4_from_non_p5_pair :
    ∀ a ∈ C₀, ∀ b ∈ C₀, a ≠ b → ¬ HasP5In H C₀ a b →
      ∀ w ∈ C₀, w ≠ a → w ≠ b → HasP4In H C₀ a w ∨ HasP4In H C₀ b w

private lemma extR3_ext_nbr_le_two {V : Type*} [Fintype V] {G H : SimpleGraph V}
    (hC6 : IsC6Free G) (hHG : H ≤ G) {C₀ : Finset V} (hext : ExtR3Props H C₀)
    {z : V} (hz : z ∉ C₀) : (G.neighborFinset z ∩ C₀).card ≤ 2 := by
  by_contra hgt
  obtain ⟨T, hTZ, hT3⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ (G.neighborFinset z ∩ C₀).card)
  obtain ⟨a, haT, b, hbT, _, hp5⟩ := hext.p5_on_triple T (hTZ.trans Finset.inter_subset_right) hT3
  exact hasP5In_no_common_ext_nbr hC6 hz (hp5.mono hHG)
    ((mem_neighborFinset G z a).mp (Finset.mem_inter.mp (hTZ haT)).1)
    ((mem_neighborFinset G z b).mp (Finset.mem_inter.mp (hTZ hbT)).1)

private lemma extR3_sub_of_pair {V : Type*} [Fintype V] {G H : SimpleGraph V}
    (hC6 : IsC6Free G) (hHG : H ≤ G) {C₀ : Finset V} (hext : ExtR3Props H C₀)
    {u x : V} (hu : u ∉ C₀) (hx : x ∉ C₀) (hux : u ≠ x) (hux_G : G.Adj u x)
    (hA2 : (G.neighborFinset u ∩ C₀).card = 2) :
    G.neighborFinset x ∩ C₀ ⊆ G.neighborFinset u ∩ C₀ := by
  obtain ⟨a, b, hab, hA_eq⟩ := Finset.card_eq_two.mp hA2
  have haA : a ∈ G.neighborFinset u ∩ C₀ := by rw [hA_eq]; exact Finset.mem_insert_self a {b}
  have hbA : b ∈ G.neighborFinset u ∩ C₀ := by
    rw [hA_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have hnp5 : ¬ HasP5In H C₀ a b := fun hp5 => hasP5In_no_common_ext_nbr hC6 hu (hp5.mono hHG)
    ((mem_neighborFinset G u a).mp (Finset.mem_inter.mp haA).1)
    ((mem_neighborFinset G u b).mp (Finset.mem_inter.mp hbA).1)
  intro w hwB
  by_contra hwA
  have hwC : w ∈ C₀ := (Finset.mem_inter.mp hwB).2
  have hxw : G.Adj x w := (mem_neighborFinset G x w).mp (Finset.mem_inter.mp hwB).1
  rcases hext.p4_from_non_p5_pair a (Finset.mem_inter.mp haA).2 b (Finset.mem_inter.mp hbA).2
      hab hnp5 w hwC (fun h => hwA (h ▸ haA)) (fun h => hwA (h ▸ hbA)) with hp4 | hp4
  · exact hasP4In_no_ext_edge hC6 hu hx hux (hp4.mono hHG) hux_G
      ((mem_neighborFinset G u a).mp (Finset.mem_inter.mp haA).1) hxw
  · exact hasP4In_no_ext_edge hC6 hu hx hux (hp4.mono hHG) hux_G
      ((mem_neighborFinset G u b).mp (Finset.mem_inter.mp hbA).1) hxw

/-- `ExtR3` vertex cover criterion (`PROOF_1C_D8.md` Lemma C8/C9): under `ExtR3Props H C₀`,
    no edge `s(u, x) ∈ S` can have `u ∉ C₀, x ∉ C₀`. -/
theorem extR3_vertex_cover_criterion {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hC6 : IsC6Free G) {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {C₀ : Finset V} (hext : ExtR3Props (edgeInducedGraph G S hS.1) C₀)
    {u x : V} (hu : u ∉ C₀) (hx : x ∉ C₀) (hux : u ≠ x) (he : s(u, x) ∈ S) :
    False := by
  set H := edgeInducedGraph G S hS.1
  have hHG : H ≤ G := edgeInducedGraph_le G S hS.1
  have hux_H : H.Adj u x := H.mem_edgeSet.mp (H.mem_edgeFinset.mp
    ((edgeInducedGraph_edgeFinset G S hS.1).symm ▸ he))
  have hux_G : G.Adj u x := hHG hux_H
  let A := G.neighborFinset u ∩ C₀
  let B := G.neighborFinset x ∩ C₀
  have hA_le2 : A.card ≤ 2 := extR3_ext_nbr_le_two hC6 hHG hext hu
  have hB_le2 : B.card ≤ 2 := extR3_ext_nbr_le_two hC6 hHG hext hx
  have hK_le2 : (A ∪ B).card ≤ 2 := by
    by_cases hA2 : A.card = 2
    · rw [Finset.union_eq_left.mpr (extR3_sub_of_pair hC6 hHG hext hu hx hux hux_G hA2)]
      exact hA_le2
    · by_cases hB2 : B.card = 2
      · rw [Finset.union_eq_right.mpr
          (extR3_sub_of_pair hC6 hHG hext hx hu hux.symm hux_G.symm hB2)]
        exact hB_le2
      · have h1 := Finset.card_union_le A B; omega
  obtain ⟨v, hvC, w, hwC, hvw_H, hvK, hwK⟩ := hext.no_two_cover (A ∪ B)
    (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right) hK_le2
  have hvw_S : s(v, w) ∈ S :=
    (edgeInducedGraph_edgeFinset G S hS.1) ▸ (H.mem_edgeFinset.mpr (H.mem_edgeSet.mpr hvw_H))
  obtain ⟨p, q, hp, hq, hpq⟩ := hS.2 s(u, x) he s(v, w) hvw_S
  have hmem_ux : p = u ∨ p = x := by simpa only [Sym2.mem_iff] using hp
  have hmem_vw : q = v ∨ q = w := by simpa only [Sym2.mem_iff] using hq
  rcases hpq with hpq_eq | hadj
  · rcases hmem_ux with hp_eq | hp_eq <;> rcases hmem_vw with hq_eq | hq_eq
    · exact hu (by rw [← hp_eq, hpq_eq, hq_eq]; exact hvC)
    · exact hu (by rw [← hp_eq, hpq_eq, hq_eq]; exact hwC)
    · exact hx (by rw [← hp_eq, hpq_eq, hq_eq]; exact hvC)
    · exact hx (by rw [← hp_eq, hpq_eq, hq_eq]; exact hwC)
  · rcases hmem_ux with hp_eq | hp_eq <;> rcases hmem_vw with hq_eq | hq_eq
    · exact hvK (Finset.mem_union_left B (Finset.mem_inter.mpr
        ⟨(mem_neighborFinset G u v).mpr (hp_eq ▸ hq_eq ▸ hadj), hvC⟩))
    · exact hwK (Finset.mem_union_left B (Finset.mem_inter.mpr
        ⟨(mem_neighborFinset G u w).mpr (hp_eq ▸ hq_eq ▸ hadj), hwC⟩))
    · exact hvK (Finset.mem_union_right A (Finset.mem_inter.mpr
        ⟨(mem_neighborFinset G x v).mpr (hp_eq ▸ hq_eq ▸ hadj), hvC⟩))
    · exact hwK (Finset.mem_union_right A (Finset.mem_inter.mpr
        ⟨(mem_neighborFinset G x w).mpr (hp_eq ▸ hq_eq ▸ hadj), hwC⟩))

/-- `ContainsF1 H C₀`: `H[C₀]` contains `K₁ ∨ P₄` (`7` edges: `a` universal, `b-c-d-e` path). -/
def ContainsF1 {V : Type*} (H : SimpleGraph V) (C₀ : Finset V) : Prop :=
  ∃ a ∈ C₀, ∃ b ∈ C₀, ∃ c ∈ C₀, ∃ d ∈ C₀, ∃ e ∈ C₀,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
    H.Adj a b ∧ H.Adj a c ∧ H.Adj a d ∧ H.Adj a e ∧
    H.Adj b c ∧ H.Adj c d ∧ H.Adj d e

/-- `ContainsF2 H C₀`: `H[C₀]` contains `complement(P₃ + K₂)` (`7` edges: `{a,b} × {c,d,e}` plus `c-d`). -/
def ContainsF2 {V : Type*} (H : SimpleGraph V) (C₀ : Finset V) : Prop :=
  ∃ a ∈ C₀, ∃ b ∈ C₀, ∃ c ∈ C₀, ∃ d ∈ C₀, ∃ e ∈ C₀,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
    H.Adj a c ∧ H.Adj a d ∧ H.Adj a e ∧
    H.Adj b c ∧ H.Adj b d ∧ H.Adj b e ∧
    H.Adj c d

private lemma eq_five_set_of_distinct {V : Type*} {C₀ : Finset V} (hC₀ : C₀.card = 5)
    {a b c d e : V} (ha : a ∈ C₀) (hb : b ∈ C₀) (hc : c ∈ C₀) (hd : d ∈ C₀) (he : e ∈ C₀)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    C₀ = {a, b, c, d, e} := by
  refine (Finset.eq_of_subset_of_card_le (fun z hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h | h | h | h <;> rw [h] <;> assumption) ?_).symm
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hae]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd, hbe]),
    Finset.card_insert_of_notMem (by simp [hcd, hce]),
    Finset.card_insert_of_notMem (by simp [hde]), Finset.card_singleton, hC₀]

private lemma notMem_third_of_card_le_two {V : Type*} {K : Finset V} (hK2 : K.card ≤ 2)
    {x y z : V} (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    z ∉ K := by
  intro hz
  have hsub : ({x, y, z} : Finset V) ⊆ K := fun w hw => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h | h | h <;> rw [h] <;> assumption
  have h3 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz] at h3
  omega

theorem extR3_F1_props {V : Type*} (H : SimpleGraph V) {C₀ : Finset V}
    (hC₀ : C₀.card = 5) (hF1 : ContainsF1 H C₀) : ExtR3Props H C₀ := by
  rcases hF1 with ⟨a, ha, b, hb, c, hc, d, hd, e, he,
    hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde,
    eab, eac, ead, eae, ebc, ecd, ede⟩
  have hC₀_eq := eq_five_set_of_distinct hC₀ ha hb hc hd he
    hab hac had hae hbc hbd hbe hcd hce hde
  have hp5_ab : HasP5In H C₀ a b := ⟨ha, hb, e, he, d, hd, c, hc, hae, had, hac, hab,
    hde.symm, hce.symm, hbe.symm, hcd.symm, hbd.symm, hbc.symm, eae, ede.symm, ecd.symm, ebc.symm⟩
  have hp5_ae : HasP5In H C₀ a e := ⟨ha, he, b, hb, c, hc, d, hd, hab, hac, had, hae,
    hbc, hbd, hbe, hcd, hce, hde, eab, ebc, ecd, ede⟩
  have hp5_bc : HasP5In H C₀ b c := ⟨hb, hc, a, ha, e, he, d, hd, hab.symm, hbe, hbd, hbc,
    hae, had, hac, hde.symm, hce.symm, hcd.symm, eab.symm, eae, ede.symm, ecd.symm⟩
  have hp5_bd : HasP5In H C₀ b d := ⟨hb, hd, c, hc, a, ha, e, he, hbc, hab.symm, hbe, hbd,
    hac.symm, hce, hcd, hae, had, hde.symm, ebc, eac.symm, eae, ede.symm⟩
  have hp5_be : HasP5In H C₀ b e := ⟨hb, he, c, hc, d, hd, a, ha, hbc, hbd, hab.symm, hbe,
    hcd, hac.symm, hce, had.symm, hde, hae, ebc, ecd, ead.symm, eae⟩
  have hp5_cd : HasP5In H C₀ c d := ⟨hc, hd, b, hb, a, ha, e, he, hbc.symm, hac.symm, hce, hcd,
    hab.symm, hbe, hbd, hae, had, hde.symm, ebc.symm, eab.symm, eae, ede.symm⟩
  have hp5_ce : HasP5In H C₀ c e := ⟨hc, he, b, hb, a, ha, d, hd, hbc.symm, hac.symm, hcd, hce,
    hab.symm, hbd, hbe, had, hae, hde, ebc.symm, eab.symm, ead, ede⟩
  have hp5_de : HasP5In H C₀ d e := ⟨hd, he, c, hc, b, hb, a, ha, hcd.symm, hbd.symm, had.symm, hde,
    hbc.symm, hac.symm, hce, hab.symm, hbe, hae, ecd.symm, ebc.symm, eab.symm, eae⟩
  refine ⟨?_, ?_, ?_⟩
  · intro T hTC hT3
    by_cases hbT : b ∈ T
    · obtain ⟨y, hy⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem hbT, hT3]; omega : 0 < (T.erase b).card)
      have hyb : y ≠ b := (Finset.mem_erase.mp hy).1
      have hyT : y ∈ T := (Finset.mem_erase.mp hy).2
      have hyC := hTC hyT
      rw [hC₀_eq] at hyC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hyC
      rcases hyC with h | h | h | h | h
      · exact ⟨b, hbT, y, hyT, hyb.symm, by rw [h]; exact hp5_ab.symm⟩
      · exact absurd h hyb
      · exact ⟨b, hbT, y, hyT, hyb.symm, by rw [h]; exact hp5_bc⟩
      · exact ⟨b, hbT, y, hyT, hyb.symm, by rw [h]; exact hp5_bd⟩
      · exact ⟨b, hbT, y, hyT, hyb.symm, by rw [h]; exact hp5_be⟩
    · have her : 2 ≤ (T.erase a).card := by
        by_cases haT : a ∈ T
        · rw [Finset.card_erase_of_mem haT, hT3]
        · rw [Finset.erase_eq_of_notMem haT, hT3]; omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (T.erase a).card)
      have hxa : x ≠ a := (Finset.mem_erase.mp hx).1; have hxT : x ∈ T := (Finset.mem_erase.mp hx).2
      have hya : y ≠ a := (Finset.mem_erase.mp hy).1; have hyT : y ∈ T := (Finset.mem_erase.mp hy).2
      have hxb : x ≠ b := fun h => hbT (h ▸ hxT); have hyb : y ≠ b := fun h => hbT (h ▸ hyT)
      have hxC := hTC hxT; have hyC := hTC hyT
      rw [hC₀_eq] at hxC hyC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxC hyC
      refine ⟨x, hxT, y, hyT, hxy, ?_⟩
      rcases hxC with h1 | h1 | h1 | h1 | h1
      all_goals try exact absurd h1 hxa
      all_goals try exact absurd h1 hxb
      all_goals rcases hyC with h2 | h2 | h2 | h2 | h2
      all_goals try exact absurd h2 hya
      all_goals try exact absurd h2 hyb
      all_goals try exact absurd (h1.trans h2.symm) hxy
      all_goals rw [h1, h2]
      all_goals first
        | exact hp5_cd | exact hp5_ce | exact hp5_cd.symm | exact hp5_de
        | exact hp5_ce.symm | exact hp5_de.symm
  · intro K _hKC hK2
    by_cases haK : a ∈ K
    · by_cases hbK : b ∈ K
      · exact ⟨d, hd, e, he, ede, notMem_third_of_card_le_two hK2 haK hbK hab had hbd,
          notMem_third_of_card_le_two hK2 haK hbK hab hae hbe⟩
      · by_cases hcK : c ∈ K
        · exact ⟨d, hd, e, he, ede, notMem_third_of_card_le_two hK2 haK hcK hac had hcd,
            notMem_third_of_card_le_two hK2 haK hcK hac hae hce⟩
        · exact ⟨b, hb, c, hc, ebc, hbK, hcK⟩
    · by_cases hbK : b ∈ K
      · by_cases hcK : c ∈ K
        · exact ⟨a, ha, d, hd, ead, haK, notMem_third_of_card_le_two hK2 hbK hcK hbc hbd hcd⟩
        · exact ⟨a, ha, c, hc, eac, haK, hcK⟩
      · exact ⟨a, ha, b, hb, eab, haK, hbK⟩
  · intro x hx y hy hxy hnp5 w hw hwx hwy
    have haw : ∀ z ∈ C₀, z ≠ a → HasP4In H C₀ a z := fun z hz hza => by
      rw [hC₀_eq] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h | h | h | h
      · exact absurd h hza
      · exact h ▸ ⟨ha, hb, d, hd, c, hc, had, hac, hab, hcd.symm, hbd.symm, hbc.symm, ead, ecd.symm, ebc.symm⟩
      · exact h ▸ ⟨ha, hc, e, he, d, hd, hae, had, hac, hde.symm, hce.symm, hcd.symm, eae, ede.symm, ecd.symm⟩
      · exact h ▸ ⟨ha, hd, b, hb, c, hc, hab, hac, had, hbc, hbd, hcd, eab, ebc, ecd⟩
      · exact h ▸ ⟨ha, he, c, hc, d, hd, hac, had, hae, hcd, hce, hde, eac, ecd, ede⟩
    have hax : x = a ∨ y = a := by
      by_contra hnot
      have hxa : x ≠ a := fun h => hnot (Or.inl h)
      have hya : y ≠ a := fun h => hnot (Or.inr h)
      apply hnp5
      rw [hC₀_eq] at hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with h1 | h1 | h1 | h1 | h1
      all_goals try exact absurd h1 hxa
      all_goals rcases hy with h2 | h2 | h2 | h2 | h2
      all_goals try exact absurd h2 hya
      all_goals try exact absurd (h1.trans h2.symm) hxy
      all_goals rw [h1, h2]
      all_goals first
        | exact hp5_bc | exact hp5_bd | exact hp5_be | exact hp5_bc.symm
        | exact hp5_cd | exact hp5_ce | exact hp5_bd.symm | exact hp5_cd.symm
        | exact hp5_de | exact hp5_be.symm | exact hp5_ce.symm | exact hp5_de.symm
    rcases hax with hxa | hya
    · exact Or.inl (hxa ▸ haw w hw (hxa ▸ hwx))
    · exact Or.inr (hya ▸ haw w hw (hya ▸ hwy))

theorem extR3_F2_props {V : Type*} (H : SimpleGraph V) {C₀ : Finset V}
    (hC₀ : C₀.card = 5) (hF2 : ContainsF2 H C₀) : ExtR3Props H C₀ := by
  rcases hF2 with ⟨a, ha, b, hb, c, hc, d, hd, e, he,
    hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde,
    eac, ead, eae, ebc, ebd, ebe, ecd⟩
  have hC₀_eq := eq_five_set_of_distinct hC₀ ha hb hc hd he
    hab hac had hae hbc hbd hbe hcd hce hde
  have hp5_ac : HasP5In H C₀ a c := ⟨ha, hc, e, he, b, hb, d, hd, hae, hab, had, hac,
    hbe.symm, hde.symm, hce.symm, hbd, hbc, hcd.symm, eae, ebe.symm, ebd, ecd.symm⟩
  have hp5_ad : HasP5In H C₀ a d := ⟨ha, hd, e, he, b, hb, c, hc, hae, hab, hac, had,
    hbe.symm, hce.symm, hde.symm, hbc, hbd, hcd, eae, ebe.symm, ebc, ecd⟩
  have hp5_ae : HasP5In H C₀ a e := ⟨ha, he, c, hc, d, hd, b, hb, hac, had, hab, hae,
    hcd, hbc.symm, hce, hbd.symm, hde, hbe, eac, ecd, ebd.symm, ebe⟩
  have hp5_bc : HasP5In H C₀ b c := ⟨hb, hc, e, he, a, ha, d, hd, hbe, hab.symm, hbd, hbc,
    hae.symm, hde.symm, hce.symm, had, hac, hcd.symm, ebe, eae.symm, ead, ecd.symm⟩
  have hp5_bd : HasP5In H C₀ b d := ⟨hb, hd, e, he, a, ha, c, hc, hbe, hab.symm, hbc, hbd,
    hae.symm, hce.symm, hde.symm, hac, had, hcd, ebe, eae.symm, eac, ecd⟩
  have hp5_be : HasP5In H C₀ b e := ⟨hb, he, c, hc, d, hd, a, ha, hbc, hbd, hab.symm, hbe,
    hcd, hac.symm, hce, had.symm, hde, hae, ebc, ecd, ead.symm, eae⟩
  have hp5_cd : HasP5In H C₀ c d := ⟨hc, hd, a, ha, e, he, b, hb, hac.symm, hce, hbc.symm, hcd,
    hae, hab, had, hbe.symm, hde.symm, hbd, eac.symm, eae, ebe.symm, ebd⟩
  have hp5_ce : HasP5In H C₀ c e := ⟨hc, he, a, ha, d, hd, b, hb, hac.symm, hcd, hbc.symm, hce,
    had, hab, hae, hbd.symm, hde, hbe, eac.symm, ead, ebd.symm, ebe⟩
  have hp5_de : HasP5In H C₀ d e := ⟨hd, he, a, ha, c, hc, b, hb, had.symm, hcd.symm, hbd.symm, hde,
    hac, hab, hae, hbc.symm, hce, hbe, ead.symm, eac, ebc.symm, ebe⟩
  refine ⟨?_, ?_, ?_⟩
  · intro T hTC hT3
    have hpos : 0 < ((T.erase a).erase b).card := by
      have h1 : (T.erase a).card ≤ T.card := Finset.card_erase_le
      have h2 : T.card - 1 ≤ (T.erase a).card := Finset.pred_card_le_card_erase
      have h3 : (T.erase a).card - 1 ≤ ((T.erase a).erase b).card := Finset.pred_card_le_card_erase
      omega
    obtain ⟨x, hx_er⟩ := Finset.card_pos.mp hpos
    have hxb : x ≠ b := (Finset.mem_erase.mp hx_er).1
    have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx_er).2).1
    have hxT : x ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp hx_er).2).2
    obtain ⟨y, hy_er⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hxT, hT3]; omega : 0 < (T.erase x).card)
    have hyx : y ≠ x := (Finset.mem_erase.mp hy_er).1; have hyT : y ∈ T := (Finset.mem_erase.mp hy_er).2
    have hxC := hTC hxT; have hyC := hTC hyT
    rw [hC₀_eq] at hxC hyC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxC hyC
    refine ⟨x, hxT, y, hyT, hyx.symm, ?_⟩
    rcases hxC with h1 | h1 | h1 | h1 | h1
    all_goals try exact absurd h1 hxa
    all_goals try exact absurd h1 hxb
    all_goals rcases hyC with h2 | h2 | h2 | h2 | h2
    all_goals try exact absurd (h1.trans h2.symm) hyx.symm
    all_goals rw [h1, h2]
    all_goals first
      | exact hp5_ac.symm | exact hp5_bc.symm | exact hp5_cd | exact hp5_ce
      | exact hp5_ad.symm | exact hp5_bd.symm | exact hp5_cd.symm | exact hp5_de
      | exact hp5_ae.symm | exact hp5_be.symm | exact hp5_ce.symm | exact hp5_de.symm
  · intro K _hKC hK2
    by_cases haK : a ∈ K
    · by_cases hbK : b ∈ K
      · exact ⟨c, hc, d, hd, ecd, notMem_third_of_card_le_two hK2 haK hbK hab hac hbc,
          notMem_third_of_card_le_two hK2 haK hbK hab had hbd⟩
      · by_cases hcK : c ∈ K
        · exact ⟨b, hb, d, hd, ebd, hbK, notMem_third_of_card_le_two hK2 haK hcK hac had hcd⟩
        · exact ⟨b, hb, c, hc, ebc, hbK, hcK⟩
    · by_cases hcK : c ∈ K
      · by_cases hdK : d ∈ K
        · exact ⟨a, ha, e, he, eae, haK, notMem_third_of_card_le_two hK2 hcK hdK hcd hce hde⟩
        · exact ⟨a, ha, d, hd, ead, haK, hdK⟩
      · exact ⟨a, ha, c, hc, eac, haK, hcK⟩
  · intro x hx y hy hxy hnp5 w hw hwx hwy
    have haw : ∀ z ∈ C₀, z ≠ a → z ≠ b → HasP4In H C₀ a z := fun z hz hza hzb => by
      rw [hC₀_eq] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h | h | h | h
      · exact absurd h hza
      · exact absurd h hzb
      · exact h ▸ ⟨ha, hc, d, hd, b, hb, had, hab, hac, hbd.symm, hcd.symm, hbc, ead, ebd.symm, ebc⟩
      · exact h ▸ ⟨ha, hd, c, hc, b, hb, hac, hab, had, hbc.symm, hcd, hbd, eac, ebc.symm, ebd⟩
      · exact h ▸ ⟨ha, he, c, hc, b, hb, hac, hab, hae, hbc.symm, hce, hbe, eac, ebc.symm, ebe⟩
    have hxy_ab : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
      by_contra hnot
      apply hnp5
      rw [hC₀_eq] at hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with h1 | h1 | h1 | h1 | h1
      all_goals rcases hy with h2 | h2 | h2 | h2 | h2
      all_goals try exact absurd (h1.trans h2.symm) hxy
      all_goals try (rw [h1, h2] at hnot; exfalso; apply hnot; left; constructor <;> rfl)
      all_goals try (rw [h1, h2] at hnot; exfalso; apply hnot; right; constructor <;> rfl)
      all_goals rw [h1, h2]
      all_goals first
        | exact hp5_ac | exact hp5_ad | exact hp5_ae | exact hp5_bc
        | exact hp5_bd | exact hp5_be | exact hp5_ac.symm | exact hp5_bc.symm
        | exact hp5_cd | exact hp5_ce | exact hp5_ad.symm | exact hp5_bd.symm
        | exact hp5_cd.symm | exact hp5_de | exact hp5_ae.symm | exact hp5_be.symm
        | exact hp5_ce.symm | exact hp5_de.symm
    rcases hxy_ab with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
    · exact Or.inl (hxa ▸ haw w hw (hxa ▸ hwx) (hyb ▸ hwy))
    · exact Or.inr (hya ▸ haw w hw (hya ▸ hwy) (hxb ▸ hwx))

end LD8
