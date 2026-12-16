module

public import KGen.CCKP43M.Special_A

namespace KGen.CCKP43M

open scoped Classical
open SimpleGraph

@[expose] public section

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


end

end KGen.CCKP43M
