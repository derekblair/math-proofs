/-
  `CCKP43/Special.lean`: `(x, M)`-paths (`IsXMPath` and Prop. 3.1 endpoint lemmas),
  coordinate-free `x`-special matchings (`IsXSpecial`, `specialA`, `specialA_card`,
  `specialA_disjoint_mates`), Observation 4.1(a)-(b) (`obs41_a`, `obs41_b`),
  and size-4/size-5 special-matching lemmas (`special_card4_has_C6`, `special_card5_has_triangle`).
-/

import CCKP43.Defs

namespace CCKP43

open scoped Classical
open SimpleGraph

/-! ### 1. `(x, M)`-Paths and Endpoint Properties (Proposition 3.1) -/

/-- An `(x, M)`-path of length `ℓ ≥ 1` ending at `r` represented as a vertex list `P`. -/
structure IsXMPath {V : Type*} (G : SimpleGraph V) (M : Finset (Sym2 V))
    (x r : V) (ℓ : ℕ) (P : List V) : Prop where
  len_pos : 1 ≤ ℓ
  length_eq : P.length = ℓ + 1
  nodup : P.Nodup
  chain : P.IsChain G.Adj
  verts_sub : ∀ v ∈ P, v ∈ MVerts M
  head_eq : P.head? = some x
  last_eq : P.getLast? = some r
  last_edge_not_mem : ∀ h : pathEdges P ≠ [], (pathEdges P).getLast h ∉ M
  matching_edges_in : ∀ u ∈ P, ∀ v ∈ P, s(u, v) ∈ M → s(u, v) ∈ pathEdges P

lemma IsXMPath.head_mem {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    {x r : V} {ℓ : ℕ} {P : List V} (hP : IsXMPath G M x r ℓ P) : x ∈ P :=
  List.mem_of_head? hP.head_eq

lemma IsXMPath.last_mem {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    {x r : V} {ℓ : ℕ} {P : List V} (hP : IsXMPath G M x r ℓ P) : r ∈ P :=
  List.mem_of_getLast? hP.last_eq

lemma IsXMPath.end_mate_not_mem {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (_hM : IsMatchingSet G M) {x r : V} {ℓ : ℕ} {P : List V}
    (hP : IsXMPath G M x r ℓ P) :
    mate M r ∉ P := by
  intro hr'
  have hr_mem : r ∈ P := hP.last_mem
  have hr_mv : r ∈ MVerts M := hP.verts_sub r hr_mem
  have hspec : s(r, mate M r) ∈ M := mate_spec hr_mv
  have hed : s(r, mate M r) ∈ pathEdges P := hP.matching_edges_in r hr_mem (mate M r) hr' hspec
  obtain ⟨hne, heq⟩ := mem_pathEdges_of_last hP.nodup hP.last_eq hed (Sym2.mem_mk_left _ _)
  exact hP.last_edge_not_mem hne (heq ▸ hspec)

lemma IsXMPath.end_ne_start_and_mate {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet G M) {x r : V} {ℓ : ℕ} {P : List V}
    (hP : IsXMPath G M x r ℓ P) :
    r ≠ x ∧ r ≠ mate M x := by
  refine ⟨?_, ?_⟩
  · intro hrx
    have hlen : 2 ≤ P.length := by have := hP.len_pos; have := hP.length_eq; omega
    match P, hlen with
    | a :: b :: t, _ =>
      have ha : a = x := by simpa using hP.head_eq
      have hr : (b :: t).getLast (List.cons_ne_nil b t) = r := by
        have hlast := hP.last_eq
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a (b :: t)), Option.some.injEq] at hlast
        exact hlast
      have hrmem : r ∈ b :: t := hr ▸ List.getLast_mem (List.cons_ne_nil b t)
      have hnd := (List.nodup_cons.mp hP.nodup).1
      exact hnd (ha ▸ hrx ▸ hrmem)
  · intro hrm
    have hx_mv : x ∈ MVerts M := hP.verts_sub x hP.head_mem
    have hmr : mate M r = x := hrm ▸ mate_mate hM hx_mv
    exact hP.end_mate_not_mem hM (hmr ▸ hP.head_mem)

lemma IsXMPath.end_edge_ne_start_edge {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet G M) {x r : V} {ℓ : ℕ} {P : List V}
    (hP : IsXMPath G M x r ℓ P) :
    s(r, mate M r) ≠ s(x, mate M x) := by
  have hr_mv : r ∈ MVerts M := hP.verts_sub r hP.last_mem
  have hx_mv : x ∈ MVerts M := hP.verts_sub x hP.head_mem
  rw [ne_eq, same_edge_iff hM hr_mv hx_mv]
  rintro (h | h)
  · exact (hP.end_ne_start_and_mate hM).1 h
  · exact (hP.end_ne_start_and_mate hM).2 h

/-! ### 2. Coordinate-Free `x`-Special Matching (`IsXSpecial`, Proposition 3.2) -/

/-- Neighbors of `x` in `V(M \ {xx'})`. -/
noncomputable def specialA {V : Type*} (G : SimpleGraph V) (M : Finset (Sym2 V)) (x : V) :
    Finset V :=
  (MVerts (M.erase s(x, mate M x))).filter (G.Adj x)

/-- Coordinate-free characterization of `M` being `x`-special. -/
structure IsXSpecial {V : Type*} (G : SimpleGraph V) (M : Finset (Sym2 V)) (x : V) : Prop where
  mem : x ∈ MVerts M
  mate_isolated : ∀ u ∈ MVerts M, G.Adj (mate M x) u → u = x
  unique_nbr_per_edge : ∀ e ∈ M.erase s(x, mate M x),
    ∃ u ∈ e, G.Adj x u ∧ ¬ G.Adj x (mate M u)
  a_deg_two : ∀ u ∈ specialA G M x, ∀ v ∈ MVerts M, G.Adj u v → v = x ∨ v = mate M u
  b_clique : ∀ u ∈ specialA G M x, ∀ v ∈ specialA G M x, u ≠ v →
    G.Adj (mate M u) (mate M v)

private lemma not_adj_mate_of_unique {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {x : V}
    (hM : IsMatchingSet G M) (hx : x ∈ MVerts M)
    (huniq : ∀ e ∈ M.erase s(x, mate M x), ∃ u ∈ e, G.Adj x u ∧ ¬ G.Adj x (mate M u))
    {u : V} (hu : u ∈ specialA G M x) :
    ¬ G.Adj x (mate M u) := by
  rw [specialA, Finset.mem_filter] at hu
  obtain ⟨hum, hne_x, hne_x'⟩ := (mem_MVerts_erase_iff hM hx).mp hu.1
  have he_mem : s(u, mate M u) ∈ M.erase s(x, mate M x) := by
    refine Finset.mem_erase.mpr ⟨?_, mate_spec hum⟩
    rw [ne_eq, same_edge_iff hM hum hx]
    rintro (rfl | rfl)
    · exact hne_x rfl
    · exact hne_x' rfl
  obtain ⟨w, hw, _, hxw'⟩ := huniq _ he_mem
  rw [Sym2.mem_iff] at hw
  rcases hw with rfl | rfl
  · exact hxw'
  · rw [mate_mate hM hum] at hxw'
    exact False.elim (hxw' hu.2)

lemma specialA_not_adj_mate {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {x : V}
    (hM : IsMatchingSet G M) (hsp : IsXSpecial G M x) {u : V} (hu : u ∈ specialA G M x) :
    ¬ G.Adj x (mate M u) :=
  not_adj_mate_of_unique hM hsp.mem hsp.unique_nbr_per_edge hu

lemma specialA_card {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {x : V}
    (hM : IsMatchingSet G M) (hsp : IsXSpecial G M x) :
    (specialA G M x).card = M.card - 1 := by
  have heq : (specialA G M x).card = (M.erase s(x, mate M x)).card := by
    refine Finset.card_bij (fun u _ => s(u, mate M u)) ?_ ?_ ?_
    · intro u hu
      have hu' := hu
      rw [specialA, Finset.mem_filter] at hu'
      obtain ⟨hum, hnx, hnx'⟩ := (mem_MVerts_erase_iff hM hsp.mem).mp hu'.1
      refine Finset.mem_erase.mpr ⟨?_, mate_spec hum⟩
      rw [ne_eq, same_edge_iff hM hum hsp.mem]
      rintro (rfl | rfl)
      · exact hnx rfl
      · exact hnx' rfl
    · intro u₁ hu₁ u₂ hu₂ heq
      have hu₁' := (mem_MVerts_erase_iff hM hsp.mem).mp (Finset.mem_filter.mp hu₁).1
      have hu₂' := (mem_MVerts_erase_iff hM hsp.mem).mp (Finset.mem_filter.mp hu₂).1
      rw [same_edge_iff hM hu₁'.1 hu₂'.1] at heq
      rcases heq with rfl | heq
      · rfl
      · exfalso
        have h1 : G.Adj x u₁ := (Finset.mem_filter.mp hu₁).2
        have h2 : ¬ G.Adj x (mate M u₂) := specialA_not_adj_mate hM hsp hu₂
        exact h2 (heq ▸ h1)
    · intro e he
      obtain ⟨u, hu_e, hxu, _⟩ := hsp.unique_nbr_per_edge e he
      have he_m : e ∈ M := Finset.mem_of_mem_erase he
      obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hu_e
      have hsu : s(u, mate M u) = e := by
        have h1 : s(u, w) ∈ M := hw ▸ he_m
        rw [((mate_eq_iff hM).mp h1).2]
        exact hw.symm
      have hu_er : u ∈ MVerts (M.erase s(x, mate M x)) :=
        mem_MVerts_iff.mpr ⟨e, he, hu_e⟩
      exact ⟨u, Finset.mem_filter.mpr ⟨hu_er, hxu⟩, hsu⟩
  rw [heq, Finset.card_erase_of_mem (mate_spec hsp.mem)]

lemma specialA_disjoint_mates {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {x : V}
    (hM : IsMatchingSet G M) (hsp : IsXSpecial G M x) :
    (∀ u ∈ specialA G M x, ∀ v ∈ specialA G M x, u ≠ mate M v) ∧
    x ∉ specialA G M x ∧
    (∀ u ∈ specialA G M x, x ≠ mate M u) ∧
    (∀ u ∈ specialA G M x, mate M x ≠ u) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu v hv heq
    have h1 : G.Adj x u := (Finset.mem_filter.mp hu).2
    have h2 : ¬ G.Adj x (mate M v) := specialA_not_adj_mate hM hsp hv
    exact h2 (heq ▸ h1)
  · intro hx
    exact ((mem_MVerts_erase_iff hM hsp.mem).mp (Finset.mem_filter.mp hx).1).2.1 rfl
  · intro u hu heq
    have hu' := (mem_MVerts_erase_iff hM hsp.mem).mp (Finset.mem_filter.mp hu).1
    have hum : mate M x = u := by rw [heq, mate_mate hM hu'.1]
    exact hu'.2.2 hum.symm
  · intro u hu heq
    exact ((mem_MVerts_erase_iff hM hsp.mem).mp (Finset.mem_filter.mp hu).1).2.2 heq.symm

/-! ### 3. Observation 4.1(a)-(b) (Repair L4c) -/

private lemma mk_length2_xmPath {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet G M) {x a b : V}
    (hx : x ∈ MVerts M) (ha : a ∈ MVerts M) (hb : b ∈ MVerts M)
    (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b)
    (h_adj1 : G.Adj x a) (h_adj2 : G.Adj a b)
    (h_notM2 : s(a, b) ∉ M) (h_notM13 : s(x, b) ∉ M) :
    IsXMPath G M x b 2 [x, a, b] where
  len_pos := by omega
  length_eq := rfl
  nodup := by simp [hxa, hxb, hab]
  chain := List.isChain_cons_cons.mpr ⟨h_adj1, List.isChain_cons_cons.mpr ⟨h_adj2, .singleton b⟩⟩
  verts_sub := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  head_eq := rfl
  last_eq := rfl
  last_edge_not_mem := by
    intro _
    simpa [pathEdges] using h_notM2
  matching_edges_in := by
    intro u hu v hv huv
    have hdiag : ∀ w, s(w, w) ∉ M := fun w hw => G.loopless.irrefl w (G.mem_edgeSet.mp (hM.1 _ hw))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
    simp only [pathEdges, List.mem_cons, List.not_mem_nil, or_false]
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact False.elim (hdiag _ huv)
    · exact Or.inl rfl
    · exact False.elim (h_notM13 huv)
    · exact Or.inl Sym2.eq_swap
    · exact False.elim (hdiag _ huv)
    · exact Or.inr rfl
    · exact False.elim (h_notM13 (Sym2.eq_swap ▸ huv))
    · exact Or.inr Sym2.eq_swap
    · exact False.elim (hdiag _ huv)

private lemma obs41_a_mate_isolated {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {x : V}
    (hM : IsMatchingSet G M) (hx : x ∈ MVerts M)
    (hno : ¬ ∃ r P, IsXMPath G M x r 2 P) :
    ∀ u ∈ MVerts M, G.Adj (mate M x) u → u = x := by
  intro u hu hxu
  by_contra hux
  have hne_mx : mate M x ≠ u := G.ne_of_adj hxu
  have hnot1 : s(mate M x, u) ∉ M := fun hm =>
    hux (by rw [← mate_mate hM hx]; exact ((mate_eq_iff hM).mp hm).2.symm)
  have hnot2 : s(x, u) ∉ M := fun hm =>
    hne_mx (((mate_eq_iff hM).mp hm).2)
  exact hno ⟨u, [x, mate M x, u], mk_length2_xmPath hM hx (mate_mem_MVerts hx) hu
    (mate_ne hM hx).symm (Ne.symm hux) hne_mx (mate_adj hM hx) hxu hnot1 hnot2⟩

private lemma obs41_a_a_deg_two {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {x : V}
    (hM : IsMatchingSet G M) (hx : x ∈ MVerts M)
    (hmate : ∀ u ∈ MVerts M, G.Adj (mate M x) u → u = x)
    (hno : ¬ ∃ r P, IsXMPath G M x r 2 P) :
    ∀ u ∈ specialA G M x, ∀ v ∈ MVerts M, G.Adj u v → v = x ∨ v = mate M u := by
  intro u hu v hv huv
  by_contra hcon
  push Not at hcon
  obtain ⟨hvx, hvmu⟩ := hcon
  rw [specialA, Finset.mem_filter] at hu
  obtain ⟨hum, hux, _⟩ := (mem_MVerts_erase_iff hM hx).mp hu.1
  have hv_ne_u : v ≠ u := (G.ne_of_adj huv).symm
  have hnot_uv : s(u, v) ∉ M := fun hm => hvmu (((mate_eq_iff hM).mp hm).2.symm)
  have hnot_xv : s(x, v) ∉ M := by
    intro hm
    have hvmx : v = mate M x := ((mate_eq_iff hM).mp hm).2.symm
    rw [hvmx] at huv
    exact hux (hmate u hum huv.symm)
  exact hno ⟨v, [x, u, v], mk_length2_xmPath hM hx hum hv hux.symm (Ne.symm hvx) hv_ne_u.symm
    hu.2 huv hnot_uv hnot_xv⟩

private lemma obs41_a_unique_nbr {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {x : V}
    (hM : IsMatchingSet G M) (hS : IsStrongCliqueSet G M)
    (hcard : 3 ≤ M.card) (hx : x ∈ MVerts M)
    (hmate : ∀ u ∈ MVerts M, G.Adj (mate M x) u → u = x)
    (hadeg : ∀ u ∈ specialA G M x, ∀ v ∈ MVerts M, G.Adj u v → v = x ∨ v = mate M u) :
    ∀ e ∈ M.erase s(x, mate M x), ∃ u ∈ e, G.Adj x u ∧ ¬ G.Adj x (mate M u) := by
  intro e he
  have he_m : e ∈ M := Finset.mem_of_mem_erase he
  have he_ne_x : e ≠ s(x, mate M x) := (Finset.mem_erase.mp he).1
  let y := e.out.1
  have hy_e : y ∈ e := Sym2.out_fst_mem e
  have hy_mv : y ∈ MVerts M := mem_MVerts_iff.mpr ⟨e, he_m, hy_e⟩
  have hy_er : y ∈ MVerts (M.erase s(x, mate M x)) := mem_MVerts_iff.mpr ⟨e, he, hy_e⟩
  obtain ⟨hy_nx, hy_nx'⟩ := ((mem_MVerts_erase_iff hM hx).mp hy_er).2
  have he_eq : e = s(y, mate M y) := by
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hy_e
    rw [hw, ((mate_eq_iff hM).mp (hw ▸ he_m)).2]
  have hy'_e : mate M y ∈ e := by rw [he_eq]; exact Sym2.mem_mk_right _ _
  have hboth : G.Adj x y → G.Adj x (mate M y) → False := by
    intro hxy hxy'
    have hcard_er : 1 ≤ ((M.erase s(x, mate M x)).erase e).card := by
      have h1 : (M.erase s(x, mate M x)).card = M.card - 1 :=
        Finset.card_erase_of_mem (mate_spec hx)
      have h2 : ((M.erase s(x, mate M x)).erase e).card =
          (M.erase s(x, mate M x)).card - 1 := Finset.card_erase_of_mem he
      omega
    obtain ⟨f, hf⟩ := Finset.card_pos.mp (by omega : 0 < ((M.erase s(x, mate M x)).erase e).card)
    have hf_ne_e : f ≠ e := (Finset.mem_erase.mp hf).1
    have hf_er : f ∈ M.erase s(x, mate M x) := Finset.mem_of_mem_erase hf
    have hf_ne_x : f ≠ s(x, mate M x) := (Finset.mem_erase.mp hf_er).1
    have hf_m : f ∈ M := Finset.mem_of_mem_erase hf_er
    let z := f.out.1
    have hz_f : z ∈ f := Sym2.out_fst_mem f
    have hz_mv : z ∈ MVerts M := mem_MVerts_iff.mpr ⟨f, hf_m, hz_f⟩
    have hf_eq : f = s(z, mate M z) := by
      obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hz_f
      rw [hw, ((mate_eq_iff hM).mp (hw ▸ hf_m)).2]
    have hz_f' : mate M z ∈ f := by rw [hf_eq]; exact Sym2.mem_mk_right _ _
    have hy_sp : y ∈ specialA G M x := Finset.mem_filter.mpr ⟨hy_er, hxy⟩
    have hy'_sp : mate M y ∈ specialA G M x :=
      Finset.mem_filter.mpr ⟨mem_MVerts_iff.mpr ⟨e, he, hy'_e⟩, hxy'⟩
    have check_q : ∀ {p q : V}, p ∈ specialA G M x → p ∈ e → q ∈ f → G.Adj p q → False := by
      intro p q hp hpe hqf hpq
      have hq_mv : q ∈ MVerts M := mem_MVerts_iff.mpr ⟨f, hf_m, hqf⟩
      rcases hadeg p hp q hq_mv hpq with rfl | rfl
      · exact hf_ne_x (hM.2 _ hf_m _ (mate_spec hx) q hqf (Sym2.mem_mk_left _ _))
      · have hp_mv : p ∈ MVerts M := mem_MVerts_iff.mpr ⟨e, he_m, hpe⟩
        have hep : e = s(p, mate M p) :=
          hM.2 e he_m _ (mate_spec hp_mv) p hpe (Sym2.mem_mk_left _ _)
        have hmp_e : mate M p ∈ e := by rw [hep]; exact Sym2.mem_mk_right _ _
        exact hf_ne_e (hM.2 f hf_m e he_m (mate M p) hqf hmp_e)
    rcases strongAdj_matching_edges hM hS hy_mv hz_mv (by rw [← he_eq, ← hf_eq]; exact hf_ne_e.symm)
      with h | h | h | h
    · exact check_q hy_sp hy_e hz_f h
    · exact check_q hy_sp hy_e hz_f' h
    · exact check_q hy'_sp hy'_e hz_f h
    · exact check_q hy'_sp hy'_e hz_f' h
  have hx'y : ¬ G.Adj (mate M x) y := fun h => hy_nx (hmate y hy_mv h)
  have hx'y' : ¬ G.Adj (mate M x) (mate M y) := fun h =>
    hy_nx' (by rw [← mate_mate hM hy_mv, hmate _ (mate_mem_MVerts hy_mv) h])
  rcases strongAdj_matching_edges hM hS hx hy_mv (he_eq ▸ he_ne_x.symm) with hxy | hxy' | h | h
  · exact ⟨y, hy_e, hxy, fun h2 => hboth hxy h2⟩
  · exact ⟨mate M y, hy'_e, hxy', fun h1 => hboth (by rwa [mate_mate hM hy_mv] at h1) hxy'⟩
  · exact absurd h hx'y
  · exact absurd h hx'y'

private lemma obs41_a_b_clique {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {x : V}
    (hM : IsMatchingSet G M) (hS : IsStrongCliqueSet G M) (hx : x ∈ MVerts M)
    (huniq : ∀ e ∈ M.erase s(x, mate M x), ∃ u ∈ e, G.Adj x u ∧ ¬ G.Adj x (mate M u))
    (hadeg : ∀ u ∈ specialA G M x, ∀ v ∈ MVerts M, G.Adj u v → v = x ∨ v = mate M u) :
    ∀ u ∈ specialA G M x, ∀ v ∈ specialA G M x, u ≠ v → G.Adj (mate M u) (mate M v) := by
  intro u hu v hv huv
  have hu' := (mem_MVerts_erase_iff hM hx).mp (Finset.mem_filter.mp hu).1
  have hv' := (mem_MVerts_erase_iff hM hx).mp (Finset.mem_filter.mp hv).1
  have hnv' : ¬ G.Adj x (mate M v) := not_adj_mate_of_unique hM hx huniq hv
  have hne_edge : s(u, mate M u) ≠ s(v, mate M v) := by
    rw [ne_eq, same_edge_iff hM hu'.1 hv'.1]
    rintro (rfl | heq)
    · exact huv rfl
    · exact hnv' (heq ▸ (Finset.mem_filter.mp hu).2)
  have hv_mv' : mate M v ∈ MVerts M := mate_mem_MVerts hv'.1
  have hu_mv' : mate M u ∈ MVerts M := mate_mem_MVerts hu'.1
  rcases strongAdj_matching_edges hM hS hu'.1 hv'.1 hne_edge with h | h | h | h
  · rcases hadeg u hu v hv'.1 h with rfl | rfl
    · exact absurd rfl hv'.2.1
    · exact absurd (by rw [mate_mate hM hu'.1, Sym2.eq_swap]) hne_edge
  · rcases hadeg u hu (mate M v) hv_mv' h with heq | heq
    · have : mate M x = v := by rw [← heq, mate_mate hM hv'.1]
      exact absurd this.symm hv'.2.2
    · exact absurd (mate_injOn hM hu'.1 hv'.1 heq.symm) huv
  · rcases hadeg v hv (mate M u) hu_mv' h.symm with heq | heq
    · have : mate M x = u := by rw [← heq, mate_mate hM hu'.1]
      exact absurd this.symm hu'.2.2
    · exact absurd (mate_injOn hM hu'.1 hv'.1 heq) huv
  · exact h

/-- Observation 4.1(a): For `|M| ≥ 3`, there is no length-2 `(x, M)`-path iff `M` is `x`-special. -/
theorem obs41_a {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {x : V}
    (hM : IsMatchingSet G M) (hS : IsStrongCliqueSet G M)
    (hcard : 3 ≤ M.card) (hx : x ∈ MVerts M) :
    (¬ ∃ r P, IsXMPath G M x r 2 P) ↔ IsXSpecial G M x := by
  constructor
  · intro hno
    have hmate := obs41_a_mate_isolated hM hx hno
    have hadeg := obs41_a_a_deg_two hM hx hmate hno
    have huniq := obs41_a_unique_nbr hM hS hcard hx hmate hadeg
    have hbclq := obs41_a_b_clique hM hS hx huniq hadeg
    exact ⟨hx, hmate, huniq, hadeg, hbclq⟩
  · rintro hsp ⟨r, P, hP⟩
    have hlen : P.length = 3 := by simpa using hP.length_eq
    match P, hlen with
    | [p0, a, b], _ =>
      have hp0 : p0 = x := by simpa using hP.head_eq
      subst hp0
      have hnd := hP.nodup
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_or, List.nodup_nil, and_true] at hnd
      have hxa : p0 ≠ a := hnd.1.1
      have hxb : p0 ≠ b := hnd.1.2
      have hch1 : G.Adj p0 a := (List.isChain_cons_cons.mp hP.chain).1
      have hch2 : G.Adj a b := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hP.chain).2).1
      have ha_mv : a ∈ MVerts M := hP.verts_sub a (by simp)
      have hb_mv : b ∈ MVerts M := hP.verts_sub b (by simp)
      have hlast_notM : s(a, b) ∉ M := by
        simpa [pathEdges] using hP.last_edge_not_mem (by simp [pathEdges])
      by_cases ham : a = mate M p0
      · rw [ham] at hch2
        exact hxb.symm (hsp.mate_isolated b hb_mv hch2)
      · have ha_sp : a ∈ specialA G M p0 :=
          Finset.mem_filter.mpr ⟨(mem_MVerts_erase_iff hM hx).mpr ⟨ha_mv, hxa.symm, ham⟩, hch1⟩
        rcases hsp.a_deg_two a ha_sp b hb_mv hch2 with rfl | rfl
        · exact hxb rfl
        · exact hlast_notM (mate_spec ha_mv)

private lemma specialA_map_isChain {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {x : V}
    (hsp : IsXSpecial G M x) :
    ∀ L : List V, L.Nodup → (∀ u ∈ L, u ∈ specialA G M x) → (L.map (mate M)).IsChain G.Adj
  | [], _, _ => .nil
  | [_], _, _ => .singleton _
  | a :: b :: t, hnd, hmem => by
    refine List.isChain_cons_cons.mpr ⟨?_, ?_⟩
    · have hab : a ≠ b := by
        intro heq
        rw [List.nodup_cons] at hnd
        exact hnd.1 (heq ▸ List.mem_cons_self)
      exact hsp.b_clique a (hmem a (by simp)) b (hmem b (by simp)) hab
    · exact specialA_map_isChain hsp (b :: t) hnd.of_cons fun u hu => hmem u (by simp [hu])

private lemma specialA_map_pathEdges_not_mem {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    {x : V} (hM : IsMatchingSet G M) (hsp : IsXSpecial G M x) :
    ∀ L : List V, (∀ u ∈ L, u ∈ specialA G M x) →
      ∀ e ∈ pathEdges (L.map (mate M)), e ∉ M
  | [], _, _, he => by simp [pathEdges] at he
  | [_], _, _, he => by simp [pathEdges] at he
  | a :: b :: t, hmem, e, he => by
    change e ∈ s(mate M a, mate M b) :: pathEdges ((b :: t).map (mate M)) at he
    rw [List.mem_cons] at he
    rcases he with rfl | he'
    · intro hm
      have ha_sp : a ∈ specialA G M x := hmem a (by simp)
      have hb_sp : b ∈ specialA G M x := hmem b (by simp)
      have ha_mv : a ∈ MVerts M :=
        ((mem_MVerts_erase_iff hM hsp.mem).mp (Finset.mem_filter.mp ha_sp).1).1
      have heq := ((mate_eq_iff hM).mp hm).2
      rw [mate_mate hM ha_mv] at heq
      exact (specialA_disjoint_mates hM hsp).1 a ha_sp b hb_sp heq
    · exact specialA_map_pathEdges_not_mem hM hsp (b :: t) (fun u hu => hmem u (by simp [hu])) e he'

private lemma pathEdges_cons_getLast {V : Type*} (u : V) :
    ∀ (L : List V) (h1 : pathEdges (u :: L) ≠ []) (h2 : pathEdges L ≠ []),
      (pathEdges (u :: L)).getLast h1 = (pathEdges L).getLast h2
  | [], _, h2 => absurd rfl h2
  | [_], _, h2 => absurd rfl h2
  | v :: w :: t, h1, h2 => by
    change (s(u, v) :: pathEdges (v :: w :: t)).getLast h1 = (pathEdges (v :: w :: t)).getLast h2
    exact List.getLast_cons h2

/-- Observation 4.1(b): An `x`-special matching of size `m ≥ 3` has `(x, M)`-paths of all
    lengths `ℓ ∈ {1, ..., m} \ {2}`. -/
theorem obs41_b {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {x : V} {ℓ : ℕ}
    (hM : IsMatchingSet G M) (hcard : 3 ≤ M.card) (hsp : IsXSpecial G M x)
    (hℓ1 : 1 ≤ ℓ) (hℓm : ℓ ≤ M.card) (hℓ2 : ℓ ≠ 2) :
    ∃ r P, IsXMPath G M x r ℓ P := by
  have hA_card : (specialA G M x).card = M.card - 1 := specialA_card hM hsp
  have hdisj := specialA_disjoint_mates hM hsp
  rcases Nat.eq_or_lt_of_le hℓ1 with rfl | hℓ_gt
  · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (specialA G M x).card)
    have ha_f := Finset.mem_filter.mp ha
    have ha_mv : a ∈ MVerts M := ((mem_MVerts_erase_iff hM hsp.mem).mp ha_f.1).1
    have hxa_notM : s(x, a) ∉ M := fun hm =>
      hdisj.2.2.2 a ha (((mate_eq_iff hM).mp hm).2)
    have hx_ne_a : x ≠ a := fun h => hdisj.2.1 (h ▸ ha)
    refine ⟨a, [x, a], {
      len_pos := le_rfl
      length_eq := rfl
      nodup := by simp [hx_ne_a]
      chain := List.isChain_cons_cons.mpr ⟨ha_f.2, .singleton a⟩
      verts_sub := by
        intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl <;> [exact hsp.mem; exact ha_mv]
      head_eq := rfl
      last_eq := rfl
      last_edge_not_mem := by intro _; simpa [pathEdges] using hxa_notM
      matching_edges_in := by
        intro u hu v hv huv
        have hdiag : ∀ w, s(w, w) ∉ M := fun w hw => G.loopless.irrefl w (G.mem_edgeSet.mp (hM.1 _ hw))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact absurd huv (hdiag _)
        · exact absurd huv hxa_notM
        · exact absurd (Sym2.eq_swap ▸ huv) hxa_notM
        · exact absurd huv (hdiag _)
    }⟩
  · have h3ℓ : 3 ≤ ℓ := by omega
    let L_A := (specialA G M x).toList.take (ℓ - 1)
    have hLA_len : L_A.length = ℓ - 1 := by
      simp [L_A, Finset.length_toList, hA_card]
      omega
    have hLA_nd : L_A.Nodup :=
      (specialA G M x).nodup_toList.sublist (List.take_sublist _ _)
    have hLA_sub : ∀ u ∈ L_A, u ∈ specialA G M x := fun u hu =>
      Finset.mem_toList.mp (List.mem_of_mem_take hu)
    have hLA_mv : ∀ u ∈ L_A, u ∈ MVerts M := fun u hu =>
      ((mem_MVerts_erase_iff hM hsp.mem).mp (Finset.mem_filter.mp (hLA_sub u hu)).1).1
    have h2LA : 2 ≤ L_A.length := by omega
    obtain ⟨a₂, b, t, hLA_eq⟩ : ∃ a₂ b t, L_A = a₂ :: b :: t := by
      match L_A, h2LA with
      | a₂ :: b :: t, _ => exact ⟨a₂, b, t, rfl⟩
    have ha₂_LA : a₂ ∈ L_A := by rw [hLA_eq]; simp
    have ha₂_sp : a₂ ∈ specialA G M x := hLA_sub a₂ ha₂_LA
    have ha₂_mv : a₂ ∈ MVerts M := hLA_mv a₂ ha₂_LA
    have ha₂_adj : G.Adj x a₂ := (Finset.mem_filter.mp ha₂_sp).2
    let rest := b :: t
    have hrest_ne : rest ≠ [] := List.cons_ne_nil b t
    let r := mate M (rest.getLast hrest_ne)
    let P := x :: a₂ :: L_A.map (mate M)
    have hmap_nd : (L_A.map (mate M)).Nodup :=
      hLA_nd.map_on (fun u hu v hv heq =>
        mate_injOn hM (hLA_mv u hu) (hLA_mv v hv) heq)
    have ha₂_not_map : a₂ ∉ L_A.map (mate M) := by
      rw [List.mem_map]
      rintro ⟨u, hu, heq⟩
      exact hdisj.1 a₂ ha₂_sp u (hLA_sub u hu) heq.symm
    have hx_not_map : x ∉ L_A.map (mate M) := by
      rw [List.mem_map]
      rintro ⟨u, hu, heq⟩
      exact hdisj.2.2.1 u (hLA_sub u hu) heq.symm
    have hx_ne_a₂ : x ≠ a₂ := fun h => hdisj.2.1 (h ▸ ha₂_sp)
    have hP_nd : P.Nodup := by
      simp only [P, List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨hx_ne_a₂, hx_not_map⟩, ha₂_not_map, hmap_nd⟩
    have hmap_eq : L_A.map (mate M) = mate M a₂ :: rest.map (mate M) := by
      rw [hLA_eq]; rfl
    have hP_chain : P.IsChain G.Adj := by
      have hmap_ch := specialA_map_isChain hsp L_A hLA_nd hLA_sub
      have hch2 : (a₂ :: L_A.map (mate M)).IsChain G.Adj := by
        rw [hmap_eq]
        refine List.isChain_cons_cons.mpr ⟨mate_adj hM ha₂_mv, ?_⟩
        rwa [← hmap_eq]
      exact List.isChain_cons_cons.mpr ⟨ha₂_adj, hch2⟩
    have hP_last : P.getLast? = some r := by
      have hP_eq : P = x :: a₂ :: mate M a₂ :: rest.map (mate M) := by simp [P, hmap_eq]
      have hrm : rest.map (mate M) ≠ [] := by simp [rest]
      rw [hP_eq, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]
      congr 1
      rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons (List.cons_ne_nil _ _),
        List.getLast_cons hrm, List.getLast_map]
    have hP_last_notM : ∀ h : pathEdges P ≠ [], (pathEdges P).getLast h ∉ M := by
      intro hne
      have hne1 : pathEdges (a₂ :: L_A.map (mate M)) ≠ [] := by
        rw [hmap_eq]; simp [pathEdges, rest]
      have hne2 : pathEdges (L_A.map (mate M)) ≠ [] := by
        rw [hmap_eq]; simp [pathEdges, rest]
      have hgl1 := pathEdges_cons_getLast x (a₂ :: L_A.map (mate M)) hne hne1
      have hgl2 := pathEdges_cons_getLast a₂ (L_A.map (mate M)) hne1 hne2
      rw [hgl1, hgl2]
      exact specialA_map_pathEdges_not_mem hM hsp L_A hLA_sub _ (List.getLast_mem hne2)
    refine ⟨r, P, {
      len_pos := by omega
      length_eq := by simp only [P, List.length_cons, List.length_map, hLA_len]; omega
      nodup := hP_nd
      chain := hP_chain
      verts_sub := by
        intro v hv
        simp only [P, List.mem_cons, List.mem_map] at hv
        rcases hv with rfl | rfl | ⟨u, hu, rfl⟩
        · exact hsp.mem
        · exact ha₂_mv
        · exact mate_mem_MVerts (hLA_mv u hu)
      head_eq := rfl
      last_eq := hP_last
      last_edge_not_mem := hP_last_notM
      matching_edges_in := by
        intro u hu v hv huv
        have hveq : v = mate M u := ((mate_eq_iff hM).mp huv).2.symm
        subst hveq
        have hmem_a₂ : s(a₂, mate M a₂) ∈ pathEdges P := by
          simp only [P, hmap_eq, pathEdges, List.mem_cons]
          exact Or.inr (Or.inl trivial)
        simp only [P, List.mem_cons, List.mem_map] at hu hv
        rcases hu with rfl | rfl | ⟨u₀, hu₀, rfl⟩
        · exfalso
          rcases hv with heq | heq | ⟨w, hw, heq⟩
          · exact mate_ne hM hsp.mem heq
          · exact hdisj.2.2.2 a₂ ha₂_sp heq
          · exact hdisj.2.1 ((mate_injOn hM hsp.mem (hLA_mv w hw) heq.symm) ▸ hLA_sub w hw)
        · exact hmem_a₂
        · rw [mate_mate hM (hLA_mv u₀ hu₀)] at hv
          rcases hv with rfl | rfl | ⟨w, hw, heq⟩
          · exact absurd (hLA_sub u₀ hu₀) hdisj.2.1
          · rw [mate_mate hM ha₂_mv, Sym2.eq_swap]; exact hmem_a₂
          · exact absurd heq.symm (hdisj.1 u₀ (hLA_sub u₀ hu₀) w (hLA_sub w hw))
    }⟩

/-! ### 4. Special Matchings of Sizes 4 and 5 (Repair L4c) -/

/-- Lemma 5.1: A `z`-special matching of size 4 contains a `C_6`. -/
theorem special_card4_has_C6 {V : Type*} {G : SimpleGraph V} {M' : Finset (Sym2 V)} {z : V}
    (hM' : IsMatchingSet G M') (hcard : M'.card = 4) (hsp : IsXSpecial G M' z) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 6 := by
  have hA : 2 < (specialA G M' z).card := by rw [specialA_card hM' hsp, hcard]; omega
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hA
  have hdisj := specialA_disjoint_mates hM' hsp
  have ha_mv : a ∈ MVerts M' := ((mem_MVerts_erase_iff hM' hsp.mem).mp (Finset.mem_filter.mp ha).1).1
  have hb_mv : b ∈ MVerts M' := ((mem_MVerts_erase_iff hM' hsp.mem).mp (Finset.mem_filter.mp hb).1).1
  have hc_mv : c ∈ MVerts M' := ((mem_MVerts_erase_iff hM' hsp.mem).mp (Finset.mem_filter.mp hc).1).1
  have hma_mb : mate M' a ≠ mate M' b := fun h => hab (mate_injOn hM' ha_mv hb_mv h)
  have hma_mc : mate M' a ≠ mate M' c := fun h => hac (mate_injOn hM' ha_mv hc_mv h)
  have hmb_mc : mate M' b ≠ mate M' c := fun h => hbc (mate_injOn hM' hb_mv hc_mv h)
  let L := [z, a, mate M' a, mate M' b, mate M' c, c]
  have hnd : L.Nodup := by
    simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, List.nodup_nil, not_false_eq_true, and_true]
    repeat' constructor
    · exact fun h => hdisj.2.1 (h ▸ ha)
    · exact hdisj.2.2.1 a ha
    · exact hdisj.2.2.1 b hb
    · exact hdisj.2.2.1 c hc
    · exact fun h => hdisj.2.1 (h ▸ hc)
    · exact hdisj.1 a ha a ha
    · exact hdisj.1 a ha b hb
    · exact hdisj.1 a ha c hc
    · exact hac
    · exact hma_mb
    · exact hma_mc
    · exact fun h => hdisj.1 c hc a ha h.symm
    · exact hmb_mc
    · exact fun h => hdisj.1 c hc b hb h.symm
    · exact mate_ne hM' hc_mv
  have hch : L.IsChain G.Adj := by
    refine List.isChain_cons_cons.mpr ⟨(Finset.mem_filter.mp ha).2, ?_⟩
    refine List.isChain_cons_cons.mpr ⟨mate_adj hM' ha_mv, ?_⟩
    refine List.isChain_cons_cons.mpr ⟨hsp.b_clique a ha b hb hab, ?_⟩
    refine List.isChain_cons_cons.mpr ⟨hsp.b_clique b hb c hc hbc, ?_⟩
    exact List.isChain_cons_cons.mpr ⟨(mate_adj hM' hc_mv).symm, .singleton c⟩
  exact list_to_isCycle L (by simp [L]) hnd hch (Finset.mem_filter.mp hc).2.symm

/-- Lemma 5.2: A `w`-special matching of size 5 contains a triangle on 3 distinct edges of `M'`. -/
theorem special_card5_has_triangle {V : Type*} {G : SimpleGraph V} {M' : Finset (Sym2 V)} {w : V}
    (hM' : IsMatchingSet G M') (hcard : M'.card = 5) (hsp : IsXSpecial G M' w) :
    ∃ a b c : V, a ∈ MVerts M' ∧ b ∈ MVerts M' ∧ c ∈ MVerts M' ∧
      s(a, mate M' a) ≠ s(b, mate M' b) ∧
      s(a, mate M' a) ≠ s(c, mate M' c) ∧
      s(b, mate M' b) ≠ s(c, mate M' c) ∧
      G.Adj a b ∧ G.Adj a c ∧ G.Adj b c := by
  have hA : 2 < (specialA G M' w).card := by rw [specialA_card hM' hsp, hcard]; omega
  obtain ⟨u, hu, v, hv, t, ht, huv, hut, hvt⟩ := Finset.two_lt_card.mp hA
  have hdisj := specialA_disjoint_mates hM' hsp
  have hu_mv : u ∈ MVerts M' := ((mem_MVerts_erase_iff hM' hsp.mem).mp (Finset.mem_filter.mp hu).1).1
  have hv_mv : v ∈ MVerts M' := ((mem_MVerts_erase_iff hM' hsp.mem).mp (Finset.mem_filter.mp hv).1).1
  have ht_mv : t ∈ MVerts M' := ((mem_MVerts_erase_iff hM' hsp.mem).mp (Finset.mem_filter.mp ht).1).1
  refine ⟨mate M' u, mate M' v, mate M' t,
    mate_mem_MVerts hu_mv, mate_mem_MVerts hv_mv, mate_mem_MVerts ht_mv, ?_, ?_, ?_,
    hsp.b_clique u hu v hv huv, hsp.b_clique u hu t ht hut, hsp.b_clique v hv t ht hvt⟩
  · rw [ne_eq, same_edge_iff hM' (mate_mem_MVerts hu_mv) (mate_mem_MVerts hv_mv),
      mate_mate hM' hv_mv]
    rintro (h | h)
    · exact huv (mate_injOn hM' hu_mv hv_mv h)
    · exact hdisj.1 v hv u hu h.symm
  · rw [ne_eq, same_edge_iff hM' (mate_mem_MVerts hu_mv) (mate_mem_MVerts ht_mv),
      mate_mate hM' ht_mv]
    rintro (h | h)
    · exact hut (mate_injOn hM' hu_mv ht_mv h)
    · exact hdisj.1 t ht u hu h.symm
  · rw [ne_eq, same_edge_iff hM' (mate_mem_MVerts hv_mv) (mate_mem_MVerts ht_mv),
      mate_mate hM' ht_mv]
    rintro (h | h)
    · exact hvt (mate_injOn hM' hv_mv ht_mv h)
    · exact hdisj.1 t ht v hv h.symm

#print axioms IsXMPath.end_mate_not_mem
#print axioms IsXMPath.end_ne_start_and_mate
#print axioms IsXMPath.end_edge_ne_start_edge
#print axioms specialA_card
#print axioms specialA_disjoint_mates
#print axioms obs41_a
#print axioms obs41_b
#print axioms special_card4_has_C6
#print axioms special_card5_has_triangle

end CCKP43
