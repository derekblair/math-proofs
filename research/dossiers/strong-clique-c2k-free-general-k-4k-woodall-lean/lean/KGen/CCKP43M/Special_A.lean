module

public import KGen.CCKP43M.Defs_B

/-
  `CCKP43/Special.lean`: `(x, M)`-paths (`IsXMPath` and Prop. 3.1 endpoint lemmas),
  coordinate-free `x`-special matchings (`IsXSpecial`, `specialA`, `specialA_card`,
  `specialA_disjoint_mates`), Observation 4.1(a)-(b) (`obs41_a`, `obs41_b`),
  and size-4/size-5 special-matching lemmas (`special_card4_has_C6`, `special_card5_has_triangle`).
-/

namespace KGen.CCKP43M

open scoped Classical
open SimpleGraph

@[expose] public section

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

end
end KGen.CCKP43M
