module

public import KGen.CCKP43M.PathLemma_A

namespace KGen.CCKP43M

open scoped Classical
open SimpleGraph

@[expose] public section

/-! ### 3. CCKP Lemma 4.2 (`lem_path1`, Step 7) & Failure Corollary (`xmPath_failure_cases`, Step 8) -/

private def tag4 {α : Type*} (a b c d : α) : ℕ → α
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

private def tag5 {α : Type*} (a b c d e : α) : ℕ → α
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

private lemma edge5_inj {V : Type*} {M : Finset (Sym2 V)}
    {v0 v1 v2 v3 v4 : V}
    (h01 : s(v0, mate M v0) ≠ s(v1, mate M v1)) (h02 : s(v0, mate M v0) ≠ s(v2, mate M v2))
    (h03 : s(v0, mate M v0) ≠ s(v3, mate M v3)) (h04 : s(v0, mate M v0) ≠ s(v4, mate M v4))
    (h12 : s(v1, mate M v1) ≠ s(v2, mate M v2)) (h13 : s(v1, mate M v1) ≠ s(v3, mate M v3))
    (h14 : s(v1, mate M v1) ≠ s(v4, mate M v4)) (h23 : s(v2, mate M v2) ≠ s(v3, mate M v3))
    (h24 : s(v2, mate M v2) ≠ s(v4, mate M v4)) (h34 : s(v3, mate M v3) ≠ s(v4, mate M v4)) :
    ∀ i < 5, ∀ j < 5, i ≠ j →
      tag5 s(v0, mate M v0) s(v1, mate M v1) s(v2, mate M v2) s(v3, mate M v3) s(v4, mate M v4) i ≠
      tag5 s(v0, mate M v0) s(v1, mate M v1) s(v2, mate M v2) s(v3, mate M v3) s(v4, mate M v4) j := by
  intro i hi j hj hne
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hne | exact h01 | exact h02 | exact h03 | exact h04
    | exact h01.symm | exact h12 | exact h13 | exact h14
    | exact h02.symm | exact h12.symm | exact h23 | exact h24
    | exact h03.symm | exact h13.symm | exact h23.symm | exact h34
    | exact h04.symm | exact h14.symm | exact h24.symm | exact h34.symm

private lemma distinct_edge_of_erase {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet G M) {a b : V} (ha : a ∈ MVerts M)
    (hb : b ∈ MVerts (M.erase s(a, mate M a))) :
    s(a, mate M a) ≠ s(b, mate M b) := by
  obtain ⟨hb_mv, hba, hba'⟩ := (mem_MVerts_erase_iff hM ha).mp hb
  rw [ne_eq, same_edge_iff hM ha hb_mv]
  rintro (h | h)
  · exact hba h.symm
  · exact hba' (by rw [h, mate_mate hM hb_mv])

private lemma distinct_edge_of_specialA {V : Type*} {G : SimpleGraph V} {M' : Finset (Sym2 V)}
    (hM' : IsMatchingSet G M') {y z w : V} (hsp : IsXSpecial G M' y)
    (hz : z ∈ specialA G M' y) (hw : w ∈ specialA G M' y) (hzw : z ≠ w) :
    s(z, mate M' z) ≠ s(w, mate M' w) := by
  have hz_mv := ((mem_MVerts_erase_iff hM' hsp.mem).mp (Finset.mem_filter.mp hz).1).1
  have hw_mv := ((mem_MVerts_erase_iff hM' hsp.mem).mp (Finset.mem_filter.mp hw).1).1
  rw [ne_eq, same_edge_iff hM' hz_mv hw_mv]
  rintro (h | h)
  · exact hzw h
  · exact (specialA_disjoint_mates hM' hsp).1 z hz w hw h

private lemma lem_path1_case1 {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    {x y : V} (hM : IsMatchingSet G M) (hS : IsStrongCliqueSet G M)
    (hx : x ∈ MVerts M) (hy_er : y ∈ MVerts (M.erase s(x, mate M x)))
    (hcard' : 3 ≤ (M.erase s(x, mate M x)).card) (hsp : IsXSpecial G (M.erase s(x, mate M x)) y) :
    ∃ r P, IsXMPath G M x r 3 P := by
  let M' := M.erase s(x, mate M x)
  have hsub : M' ⊆ M := Finset.erase_subset _ _
  have hM' : IsMatchingSet G M' := hM.subset hsub
  have hy_mv : y ∈ MVerts M := ((mem_MVerts_erase_iff hM hx).mp hy_er).1
  have hA : 1 < (specialA G M' y).card := by
    rw [specialA_card hM' hsp]
    dsimp [M']
    omega
  obtain ⟨z, hz, w, hw, hzw⟩ := Finset.one_lt_card.mp hA
  have hz_er := (Finset.mem_filter.mp hz).1
  have hw_er := (Finset.mem_filter.mp hw).1
  have hz_er_M := ((mem_MVerts_erase_iff hM' hy_er).mp hz_er).1
  have hw_er_M := ((mem_MVerts_erase_iff hM' hy_er).mp hw_er).1
  have hz_mv : z ∈ MVerts M := ((mem_MVerts_erase_iff hM hx).mp hz_er_M).1
  have hw_mv : w ∈ MVerts M := ((mem_MVerts_erase_iff hM hx).mp hw_er_M).1
  have hmz_eq : mate M' z = mate M z := mate_of_subset hM hsub hz_er_M
  have hmw_eq : mate M' w = mate M w := mate_of_subset hM hsub hw_er_M
  have hyz : G.Adj y z := (Finset.mem_filter.mp hz).2
  have hzw' : G.Adj (mate M z) (mate M w) := by
    rw [← hmz_eq, ← hmw_eq]; exact hsp.b_clique z hz w hw hzw
  have h01 := distinct_edge_of_erase hM hx hy_er
  have h02 := distinct_edge_of_erase hM hx hz_er_M
  have h03 := distinct_edge_of_erase hM hx hw_er_M
  have h12 : s(y, mate M y) ≠ s(z, mate M z) := by
    rw [← mate_of_subset hM hsub hy_er, ← hmz_eq]; exact distinct_edge_of_erase hM' hy_er hz_er
  have h13 : s(y, mate M y) ≠ s(w, mate M w) := by
    rw [← mate_of_subset hM hsub hy_er, ← hmw_eq]; exact distinct_edge_of_erase hM' hy_er hw_er
  have h23 : s(z, mate M z) ≠ s(w, mate M w) := by
    rw [← hmz_eq, ← hmw_eq]; exact distinct_edge_of_specialA hM' hsp hz hw hzw
  let e := tag4 s(x, mate M x) s(y, mate M y) s(z, mate M z) s(w, mate M w)
  have hedge : ∀ i < 4, ∀ j < 4, i ≠ j → e i ≠ e j := by
    intro i hi j hj hne
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hne | exact h01 | exact h02 | exact h03
      | exact h01.symm | exact h12 | exact h13 | exact h02.symm | exact h12.symm | exact h23
      | exact h03.symm | exact h13.symm | exact h23.symm
  have hmem_sp : ∀ p ∈ [(x, 0), (mate M x, 0), (y, 1), (z, 2), (mate M z, 2), (mate M w, 3)],
      p.1 ∈ MVerts M ∧ p.2 < 4 ∧ s(p.1, mate M p.1) = e p.2 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hx, by omega, rfl⟩
    · exact ⟨mate_mem_MVerts hx, by omega, by dsimp [e, tag4]; rw [mate_mate hM hx, Sym2.eq_swap]; rfl⟩
    · exact ⟨hy_mv, by omega, rfl⟩
    · exact ⟨hz_mv, by omega, rfl⟩
    · exact ⟨mate_mem_MVerts hz_mv, by omega, by dsimp [e, tag4]; rw [mate_mate hM hz_mv, Sym2.eq_swap]; rfl⟩
    · exact ⟨mate_mem_MVerts hw_mv, by omega, by dsimp [e, tag4]; rw [mate_mate hM hw_mv, Sym2.eq_swap]; rfl⟩
  rcases strongAdj_matching_edges hM hS hx hz_mv h02 with hxz | hxz' | hx'z | hx'z'
  · refine ⟨mate M w, _, mk_xmPath_tagged hM 4 e hedge [(x, 0), (z, 2), (mate M z, 2), (mate M w, 3)]
      (by omega) rfl (List.isChain_cons_cons.mpr ⟨hxz, List.isChain_cons_cons.mpr ⟨mate_adj hM hz_mv,
        List.isChain_cons_cons.mpr ⟨hzw', .singleton _⟩⟩⟩)
      (fun p hp => hmem_sp p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl | rfl <;> simp))
      rfl rfl (by simp [adjTagsOnly]) (by simp [lastTwoDiff])⟩
  · refine ⟨y, _, mk_xmPath_tagged hM 4 e hedge [(x, 0), (mate M z, 2), (z, 2), (y, 1)]
      (by omega) rfl (List.isChain_cons_cons.mpr ⟨hxz', List.isChain_cons_cons.mpr ⟨(mate_adj hM hz_mv).symm,
        List.isChain_cons_cons.mpr ⟨hyz.symm, .singleton _⟩⟩⟩)
      (fun p hp => hmem_sp p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl | rfl <;> simp))
      rfl rfl (by simp [adjTagsOnly]) (by simp [lastTwoDiff])⟩
  · refine ⟨y, _, mk_xmPath_tagged hM 4 e hedge [(x, 0), (mate M x, 0), (z, 2), (y, 1)]
      (by omega) rfl (List.isChain_cons_cons.mpr ⟨mate_adj hM hx, List.isChain_cons_cons.mpr ⟨hx'z,
        List.isChain_cons_cons.mpr ⟨hyz.symm, .singleton _⟩⟩⟩)
      (fun p hp => hmem_sp p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl | rfl <;> simp))
      rfl rfl (by simp [adjTagsOnly]) (by simp [lastTwoDiff])⟩
  · refine ⟨mate M w, _, mk_xmPath_tagged hM 4 e hedge [(x, 0), (mate M x, 0), (mate M z, 2), (mate M w, 3)]
      (by omega) rfl (List.isChain_cons_cons.mpr ⟨mate_adj hM hx, List.isChain_cons_cons.mpr ⟨hx'z',
        List.isChain_cons_cons.mpr ⟨hzw', .singleton _⟩⟩⟩)
      (fun p hp => hmem_sp p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl | rfl <;> simp))
      rfl rfl (by simp [adjTagsOnly]) (by simp [lastTwoDiff])⟩

private lemma lem_path1_case2 {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    {x y : V} (hM : IsMatchingSet G M) (hS : IsStrongCliqueSet G M)
    (hx : x ∈ MVerts M) (hy_er : y ∈ MVerts (M.erase s(x, mate M x)))
    (hcard' : 4 ≤ (M.erase s(x, mate M x)).card)
    (hsp : IsXSpecial G (M.erase s(x, mate M x)) (mate M y)) :
    ∃ r P, IsXMPath G M x r 4 P := by
  let M' := M.erase s(x, mate M x)
  have hsub : M' ⊆ M := Finset.erase_subset _ _
  have hM' : IsMatchingSet G M' := hM.subset hsub
  have hy_mv : y ∈ MVerts M := ((mem_MVerts_erase_iff hM hx).mp hy_er).1
  have hy'_eq : mate M' y = mate M y := mate_of_subset hM hsub hy_er
  have hy'_er : mate M y ∈ MVerts M' := by rw [← hy'_eq]; exact mate_mem_MVerts hy_er
  have hy''_eq : mate M' (mate M y) = mate M (mate M y) := mate_of_subset hM hsub hy'_er
  have hA : 2 < (specialA G M' (mate M y)).card := by
    rw [specialA_card hM' hsp]
    dsimp [M']
    omega
  obtain ⟨z', hz', w', hw', r', hr', hzw', hzr', hwr'⟩ := Finset.two_lt_card.mp hA
  have hz'_er := (Finset.mem_filter.mp hz').1
  have hw'_er := (Finset.mem_filter.mp hw').1
  have hr'_er := (Finset.mem_filter.mp hr').1
  have hz'_er_M := ((mem_MVerts_erase_iff hM' hy'_er).mp hz'_er).1
  have hw'_er_M := ((mem_MVerts_erase_iff hM' hy'_er).mp hw'_er).1
  have hr'_er_M := ((mem_MVerts_erase_iff hM' hy'_er).mp hr'_er).1
  have hz'_mv : z' ∈ MVerts M := ((mem_MVerts_erase_iff hM hx).mp hz'_er_M).1
  have hw'_mv : w' ∈ MVerts M := ((mem_MVerts_erase_iff hM hx).mp hw'_er_M).1
  have hr'_mv : r' ∈ MVerts M := ((mem_MVerts_erase_iff hM hx).mp hr'_er_M).1
  have hmz'_eq : mate M' z' = mate M z' := mate_of_subset hM hsub hz'_er_M
  have hmw'_eq : mate M' w' = mate M w' := mate_of_subset hM hsub hw'_er_M
  have hmr'_eq : mate M' r' = mate M r' := mate_of_subset hM hsub hr'_er_M
  let z := mate M z'; let w := mate M w'; let r := mate M r'
  have hz_mv : z ∈ MVerts M := mate_mem_MVerts hz'_mv
  have hw_mv : w ∈ MVerts M := mate_mem_MVerts hw'_mv
  have hr_mv : r ∈ MVerts M := mate_mem_MVerts hr'_mv
  have hzw : G.Adj z w := by dsimp [z, w]; rw [← hmz'_eq, ← hmw'_eq]; exact hsp.b_clique z' hz' w' hw' hzw'
  have hwr : G.Adj w r := by dsimp [w, r]; rw [← hmw'_eq, ← hmr'_eq]; exact hsp.b_clique w' hw' r' hr' hwr'
  have hw'y' : G.Adj w' (mate M y) := (Finset.mem_filter.mp hw').2.symm
  have h01 := distinct_edge_of_erase hM hx hy_er
  have h02' := distinct_edge_of_erase hM hx hz'_er_M
  have h03' := distinct_edge_of_erase hM hx hw'_er_M
  have h04' := distinct_edge_of_erase hM hx hr'_er_M
  have h02 : s(x, mate M x) ≠ s(z, mate M z) := by
    rwa [show s(z, mate M z) = s(z', mate M z') from by dsimp [z]; rw [mate_mate hM hz'_mv, Sym2.eq_swap]]
  have h03 : s(x, mate M x) ≠ s(w, mate M w) := by
    rwa [show s(w, mate M w) = s(w', mate M w') from by dsimp [w]; rw [mate_mate hM hw'_mv, Sym2.eq_swap]]
  have h04 : s(x, mate M x) ≠ s(r, mate M r) := by
    rwa [show s(r, mate M r) = s(r', mate M r') from by dsimp [r]; rw [mate_mate hM hr'_mv, Sym2.eq_swap]]
  have h12 : s(y, mate M y) ≠ s(z, mate M z) := by
    rw [show s(y, mate M y) = s(mate M y, mate M' (mate M y)) from by
        rw [hy''_eq, mate_mate hM hy_mv, Sym2.eq_swap],
      show s(z, mate M z) = s(z', mate M' z') from by dsimp [z]; rw [hmz'_eq, mate_mate hM hz'_mv, Sym2.eq_swap]]
    exact distinct_edge_of_erase hM' hy'_er hz'_er
  have h13 : s(y, mate M y) ≠ s(w, mate M w) := by
    rw [show s(y, mate M y) = s(mate M y, mate M' (mate M y)) from by
        rw [hy''_eq, mate_mate hM hy_mv, Sym2.eq_swap],
      show s(w, mate M w) = s(w', mate M' w') from by dsimp [w]; rw [hmw'_eq, mate_mate hM hw'_mv, Sym2.eq_swap]]
    exact distinct_edge_of_erase hM' hy'_er hw'_er
  have h14 : s(y, mate M y) ≠ s(r, mate M r) := by
    rw [show s(y, mate M y) = s(mate M y, mate M' (mate M y)) from by
        rw [hy''_eq, mate_mate hM hy_mv, Sym2.eq_swap],
      show s(r, mate M r) = s(r', mate M' r') from by dsimp [r]; rw [hmr'_eq, mate_mate hM hr'_mv, Sym2.eq_swap]]
    exact distinct_edge_of_erase hM' hy'_er hr'_er
  have h23 : s(z, mate M z) ≠ s(w, mate M w) := by
    rw [show s(z, mate M z) = s(z', mate M' z') from by dsimp [z]; rw [hmz'_eq, mate_mate hM hz'_mv, Sym2.eq_swap],
      show s(w, mate M w) = s(w', mate M' w') from by dsimp [w]; rw [hmw'_eq, mate_mate hM hw'_mv, Sym2.eq_swap]]
    exact distinct_edge_of_specialA hM' hsp hz' hw' hzw'
  have h24 : s(z, mate M z) ≠ s(r, mate M r) := by
    rw [show s(z, mate M z) = s(z', mate M' z') from by dsimp [z]; rw [hmz'_eq, mate_mate hM hz'_mv, Sym2.eq_swap],
      show s(r, mate M r) = s(r', mate M' r') from by dsimp [r]; rw [hmr'_eq, mate_mate hM hr'_mv, Sym2.eq_swap]]
    exact distinct_edge_of_specialA hM' hsp hz' hr' hzr'
  have h34 : s(w, mate M w) ≠ s(r, mate M r) := by
    rw [show s(w, mate M w) = s(w', mate M' w') from by dsimp [w]; rw [hmw'_eq, mate_mate hM hw'_mv, Sym2.eq_swap],
      show s(r, mate M r) = s(r', mate M' r') from by dsimp [r]; rw [hmr'_eq, mate_mate hM hr'_mv, Sym2.eq_swap]]
    exact distinct_edge_of_specialA hM' hsp hw' hr' hwr'
  let e := tag5 s(x, mate M x) s(y, mate M y) s(z, mate M z) s(w, mate M w) s(r, mate M r)
  have hedge : ∀ i < 5, ∀ j < 5, i ≠ j → e i ≠ e j :=
    edge5_inj h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  have hmem_sp : ∀ p ∈ [(x, 0), (mate M x, 0), (mate M y, 1), (z, 2), (z', 2),
      (w, 3), (w', 3), (r, 4)], p.1 ∈ MVerts M ∧ p.2 < 5 ∧ s(p.1, mate M p.1) = e p.2 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hx, by omega, rfl⟩
    · exact ⟨mate_mem_MVerts hx, by omega, by dsimp [e, tag5]; rw [mate_mate hM hx, Sym2.eq_swap]; rfl⟩
    · exact ⟨mate_mem_MVerts hy_mv, by omega, by dsimp [e, tag5]; rw [mate_mate hM hy_mv, Sym2.eq_swap]; rfl⟩
    · exact ⟨hz_mv, by omega, rfl⟩
    · exact ⟨hz'_mv, by omega, by dsimp [e, tag5, z]; rw [mate_mate hM hz'_mv, Sym2.eq_swap]; rfl⟩
    · exact ⟨hw_mv, by omega, rfl⟩
    · exact ⟨hw'_mv, by omega, by dsimp [e, tag5, w]; rw [mate_mate hM hw'_mv, Sym2.eq_swap]; rfl⟩
    · exact ⟨hr_mv, by omega, rfl⟩
  have hz'z : mate M z = z' := mate_mate hM hz'_mv
  rcases strongAdj_matching_edges hM hS hx hz_mv h02 with hxz | hxz' | hx'z | hx'z'
  · refine ⟨mate M y, _, mk_xmPath_tagged hM 5 e hedge [(x, 0), (z, 2), (w, 3), (w', 3), (mate M y, 1)]
      (by omega) rfl (List.isChain_cons_cons.mpr ⟨hxz, List.isChain_cons_cons.mpr ⟨hzw,
        List.isChain_cons_cons.mpr ⟨(mate_adj hM hw'_mv).symm,
        List.isChain_cons_cons.mpr ⟨hw'y', .singleton _⟩⟩⟩⟩)
      (fun p hp => hmem_sp p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp))
      rfl rfl (by simp [adjTagsOnly]) (by simp [lastTwoDiff])⟩
  · refine ⟨r, _, mk_xmPath_tagged hM 5 e hedge [(x, 0), (z', 2), (z, 2), (w, 3), (r, 4)]
      (by omega) rfl (List.isChain_cons_cons.mpr ⟨hz'z ▸ hxz', List.isChain_cons_cons.mpr ⟨mate_adj hM hz'_mv,
        List.isChain_cons_cons.mpr ⟨hzw, List.isChain_cons_cons.mpr ⟨hwr, .singleton _⟩⟩⟩⟩)
      (fun p hp => hmem_sp p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp))
      rfl rfl (by simp [adjTagsOnly]) (by simp [lastTwoDiff])⟩
  · refine ⟨r, _, mk_xmPath_tagged hM 5 e hedge [(x, 0), (mate M x, 0), (z, 2), (w, 3), (r, 4)]
      (by omega) rfl (List.isChain_cons_cons.mpr ⟨mate_adj hM hx, List.isChain_cons_cons.mpr ⟨hx'z,
        List.isChain_cons_cons.mpr ⟨hzw, List.isChain_cons_cons.mpr ⟨hwr, .singleton _⟩⟩⟩⟩)
      (fun p hp => hmem_sp p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp))
      rfl rfl (by simp [adjTagsOnly]) (by simp [lastTwoDiff])⟩
  · refine ⟨w, _, mk_xmPath_tagged hM 5 e hedge [(x, 0), (mate M x, 0), (z', 2), (z, 2), (w, 3)]
      (by omega) rfl (List.isChain_cons_cons.mpr ⟨mate_adj hM hx, List.isChain_cons_cons.mpr ⟨hz'z ▸ hx'z',
        List.isChain_cons_cons.mpr ⟨mate_adj hM hz'_mv,
        List.isChain_cons_cons.mpr ⟨hzw, .singleton _⟩⟩⟩⟩)
      (fun p hp => hmem_sp p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp))
      rfl rfl (by simp [adjTagsOnly]) (by simp [lastTwoDiff])⟩

/-- Lemma 7.1 (CCKP Lemma 4.2, `lem:path1`): If `2 ≤ |M|`, `M` is not `x`-special, and
    `x` has a neighbor in `V(M \ {xx'})`, then `(x, M)`-paths exist of every length `1 ≤ ℓ ≤ |M| - 1`. -/
theorem lem_path1 {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {x : V} {ℓ : ℕ}
    (hM : IsMatchingSet G M) (hS : IsStrongCliqueSet G M)
    (hcard : 2 ≤ M.card) (hx : x ∈ MVerts M)
    (hnsp : ¬ IsXSpecial G M x)
    (hnbr : ∃ y ∈ MVerts (M.erase s(x, mate M x)), G.Adj x y)
    (hℓ1 : 1 ≤ ℓ) (hℓm : ℓ ≤ M.card - 1) :
    ∃ r P, IsXMPath G M x r ℓ P := by
  induction ℓ using Nat.strong_induction_on generalizing M x with
  | h ℓ ih =>
    obtain ⟨y, hy_er, hxy⟩ := hnbr
    rcases (by omega : ℓ = 1 ∨ ℓ = 2 ∨ 3 ≤ ℓ) with rfl | rfl | h3ℓ
    · have hy_mv : y ∈ MVerts M := ((mem_MVerts_erase_iff hM hx).mp hy_er).1
      have hy_ne := ((mem_MVerts_erase_iff hM hx).mp hy_er).2
      have hxy_notM : s(x, y) ∉ M := fun hm =>
        hy_ne.2 (((mate_eq_iff hM).mp hm).2.symm)
      refine ⟨y, [x, y], {
        len_pos := le_rfl
        length_eq := rfl
        nodup := by simp [hy_ne.1.symm]
        chain := List.isChain_cons_cons.mpr ⟨hxy, .singleton y⟩
        verts_sub := by
          intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl <;> [exact hx; exact hy_mv]
        head_eq := rfl
        last_eq := rfl
        last_edge_not_mem := by intro _; simpa [pathEdges] using hxy_notM
        matching_edges_in := by
          intro u hu v hv huv
          have hdiag : ∀ w, s(w, w) ∉ M := fun w hw => G.loopless.irrefl w (G.mem_edgeSet.mp (hM.1 _ hw))
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact absurd huv (hdiag _)
          · exact absurd huv hxy_notM
          · exact absurd (Sym2.eq_swap ▸ huv) hxy_notM
          · exact absurd huv (hdiag _)
      }⟩
    · have h3M : 3 ≤ M.card := by omega
      by_contra hno
      exact hnsp ((obs41_a hM hS h3M hx).mp hno)
    · let M' := M.erase s(x, mate M x)
      have hsub : M' ⊆ M := Finset.erase_subset _ _
      have hM' : IsMatchingSet G M' := hM.subset hsub
      have hS' : IsStrongCliqueSet G M' := hS.subset hsub
      have hcard' : M'.card = M.card - 1 := Finset.card_erase_of_mem (mate_spec hx)
      by_cases hex1 : ∃ r Q, IsXMPath G M' y r (ℓ - 1) Q
      · obtain ⟨r, Q, hQ⟩ := hex1
        have hpath := xmPath_prepend_nonM hM hx hy_er hxy hQ
        rw [show ℓ - 1 + 1 = ℓ by omega] at hpath
        exact ⟨r, x :: Q, hpath⟩
      · by_cases hsp_y : IsXSpecial G M' y
        · have h_eq3 : ℓ = 3 := by
            by_contra hne3
            exact hex1 (obs41_b hM' (by omega) hsp_y (by omega) (by omega) (by omega))
          subst h_eq3
          exact lem_path1_case1 hM hS hx hy_er (by change 3 ≤ M'.card; omega) hsp_y
        · by_cases hy_nbr : ∃ z ∈ MVerts (M'.erase s(y, mate M' y)), G.Adj y z
          · exact absurd (ih (ℓ - 1) (by omega) hM' hS' (by omega) hy_er hsp_y hy_nbr
              (by omega) (by omega)) hex1
          · push Not at hy_nbr
            have hy'_nbr := mate_has_nbr_of_isolated hM' hS' (by omega) hy_er hy_nbr
            have hy_edge_eq : s(y, mate M' y) = s(mate M' y, mate M' (mate M' y)) := by
              rw [mate_mate hM' hy_er, Sym2.eq_swap]
            rw [hy_edge_eq] at hy'_nbr
            have hno2 : ¬ ∃ r Q, IsXMPath G M' (mate M' y) r (ℓ - 2) Q := by
              rintro ⟨r, Q, hQ⟩
              have hlift := xmPath_lift_from_mate hM' hy_er hy_nbr hQ
              rw [show ℓ - 2 + 1 = ℓ - 1 by omega] at hlift
              exact hex1 ⟨r, y :: Q, hlift⟩
            have hsp_y' : IsXSpecial G M' (mate M' y) := by
              by_contra hnsp_y'
              exact hno2 (ih (ℓ - 2) (by omega) hM' hS' (by omega) (mate_mem_MVerts hy_er)
                hnsp_y' hy'_nbr (by omega) (by omega))
            have h_eq4 : ℓ = 4 := by
              by_contra hne4
              exact hno2 (obs41_b hM' (by omega) hsp_y' (by omega) (by omega) (by omega))
            subst h_eq4
            have hy'_eq : mate M' y = mate M y := mate_of_subset hM hsub hy_er
            rw [hy'_eq] at hsp_y'
            exact lem_path1_case2 hM hS hx hy_er (by change 4 ≤ M'.card; omega) hsp_y'

/-- Corollary 8.1 (`xmPath_failure_cases`, Repair L4a bundled): Three-case dichotomy
    when no `(v, M*)`-path of length `L` (`1 ≤ L ≤ |M*| - 1`, `3 ≤ |M*|`) exists. -/
theorem xmPath_failure_cases {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    {v : V} {L : ℕ}
    (hM : IsMatchingSet G M) (hS : IsStrongCliqueSet G M)
    (hcard : 3 ≤ M.card) (hv : v ∈ MVerts M)
    (hL1 : 1 ≤ L) (hLm : L ≤ M.card - 1)
    (hno : ¬ ∃ r P, IsXMPath G M v r L P) :
    (L = 1 ∧ ∀ u ∈ MVerts (M.erase s(v, mate M v)), ¬ G.Adj v u) ∨
    (L = 2 ∧ IsXSpecial G M v) ∨
    (L = 3 ∧ IsXSpecial G M (mate M v)) := by
  by_cases hnbr : ∃ u ∈ MVerts (M.erase s(v, mate M v)), G.Adj v u
  · have hsp : IsXSpecial G M v := by
      by_contra hnsp
      exact hno (lem_path1 hM hS (by omega) hv hnsp hnbr hL1 hLm)
    have hL2 : L = 2 := by
      by_contra hne2
      exact hno (obs41_b hM hcard hsp hL1 (by omega) hne2)
    exact Or.inr (Or.inl ⟨hL2, hsp⟩)
  · push Not at hnbr
    rcases Nat.eq_or_lt_of_le hL1 with rfl | hL_gt
    · exact Or.inl ⟨rfl, hnbr⟩
    · have hnbr' := mate_has_nbr_of_isolated hM hS (by omega) hv hnbr
      have hv_edge_eq : s(v, mate M v) = s(mate M v, mate M (mate M v)) := by
        rw [mate_mate hM hv, Sym2.eq_swap]
      rw [hv_edge_eq] at hnbr'
      have hno' : ¬ ∃ r Q, IsXMPath G M (mate M v) r (L - 1) Q := by
        rintro ⟨r, Q, hQ⟩
        have hlift := xmPath_lift_from_mate hM hv hnbr hQ
        rw [show L - 1 + 1 = L by omega] at hlift
        exact hno ⟨r, v :: Q, hlift⟩
      have hsp' : IsXSpecial G M (mate M v) := by
        by_contra hnsp'
        exact hno' (lem_path1 hM hS (by omega) (mate_mem_MVerts hv) hnsp' hnbr'
          (by omega) (by omega))
      have hL3 : L = 3 := by
        by_contra hne3
        have hL1_eq2 : L - 1 ≠ 2 := by omega
        exact hno' (obs41_b hM hcard hsp' (by omega) (by omega) hL1_eq2)
      exact Or.inr (Or.inr ⟨hL3, hsp'⟩)

#print axioms xmPath_prepend_nonM
#print axioms xmPath_lift_from_mate
#print axioms mate_has_nbr_of_isolated_edge
#print axioms mate_has_nbr_of_isolated
#print axioms lem_path1
#print axioms xmPath_failure_cases


end

end KGen.CCKP43M
