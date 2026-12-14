module

public import KGen.CCKP43M.Claims44_Helpers

namespace KGen.CCKP43M

open scoped Classical
open SimpleGraph

@[expose] public section

/-! ### 2. Claim 4.4(a): 4-Edge Fan with a `P_3` (`claim44_P3`, Step 9) -/

private lemma claim44_P3_branch2 {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet G M) (hS : IsStrongCliqueSet G M)
    {x y z w : V}
    (hx : x ∈ MVerts M) (hy : y ∈ MVerts M) (hz : z ∈ MVerts M) (hw : w ∈ MVerts M)
    (hxy_e : s(x, mate M x) ≠ s(y, mate M y))
    (hxz_e : s(x, mate M x) ≠ s(z, mate M z))
    (hxw_e : s(x, mate M x) ≠ s(w, mate M w))
    (hyz_e : s(y, mate M y) ≠ s(z, mate M z))
    (hyw_e : s(y, mate M y) ≠ s(w, mate M w))
    (hzw_e : s(z, mate M z) ≠ s(w, mate M w))
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hxw : G.Adj x w) (hyz : G.Adj y z) (hzw : G.Adj z w)
    (hcard' : (((M.erase s(x, mate M x)).erase s(y, mate M y)).erase s(z, mate M z)).card = 3)
    (hsp : IsXSpecial G (((M.erase s(x, mate M x)).erase s(y, mate M y)).erase s(z, mate M z)) w) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 6 := by
  let M' := ((M.erase s(x, mate M x)).erase s(y, mate M y)).erase s(z, mate M z)
  have hsub : M' ⊆ M := (Finset.erase_subset _ _).trans
    ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  have hM' : IsMatchingSet G M' := hM.subset hsub
  have hA : 1 < (specialA G M' w).card := by rw [specialA_card hM' hsp, hcard']; omega
  obtain ⟨s, hs, r, hr, hsr⟩ := Finset.one_lt_card.mp hA
  have hs_er := (Finset.mem_filter.mp hs).1
  have hr_er := (Finset.mem_filter.mp hr).1
  have hs_er_M := ((mem_MVerts_erase_iff hM' hsp.mem).mp hs_er).1
  have hr_er_M := ((mem_MVerts_erase_iff hM' hsp.mem).mp hr_er).1
  have hs_mv : s ∈ MVerts M := mem_MVerts_of_mem_subset hsub hs_er_M
  have hr_mv : r ∈ MVerts M := mem_MVerts_of_mem_subset hsub hr_er_M
  have hms : mate M' s = mate M s := mate_of_subset hM hsub hs_er_M
  have hmr : mate M' r = mate M r := mate_of_subset hM hsub hr_er_M
  have hws : G.Adj w s := (Finset.mem_filter.mp hs).2
  have hwr : G.Adj w r := (Finset.mem_filter.mp hr).2
  have hsr' : G.Adj (mate M s) (mate M r) := by
    rw [← hms, ← hmr]; exact hsp.b_clique s hs r hr hsr
  have h_not3 : ∀ v ∈ MVerts M',
      s(v, mate M v) ≠ s(x, mate M x) ∧ s(v, mate M v) ≠ s(y, mate M y) ∧
      s(v, mate M v) ≠ s(z, mate M z) := by
    intro v hv
    have hm : s(v, mate M v) ∈ M' := by
      rw [← mate_of_subset hM hsub hv]; exact mate_spec hv
    simp only [M', Finset.mem_erase] at hm
    exact ⟨hm.2.2.1, hm.2.1, hm.1⟩
  have hxs_e : s(x, mate M x) ≠ s(s, mate M s) := (h_not3 s hs_er_M).1.symm
  have hys_e : s(y, mate M y) ≠ s(s, mate M s) := (h_not3 s hs_er_M).2.1.symm
  have hzs_e : s(z, mate M z) ≠ s(s, mate M s) := (h_not3 s hs_er_M).2.2.symm
  have hxr_e : s(x, mate M x) ≠ s(r, mate M r) := (h_not3 r hr_er_M).1.symm
  have hyr_e : s(y, mate M y) ≠ s(r, mate M r) := (h_not3 r hr_er_M).2.1.symm
  have hzr_e : s(z, mate M z) ≠ s(r, mate M r) := (h_not3 r hr_er_M).2.2.symm
  have hws_e : s(w, mate M w) ≠ s(s, mate M s) := by
    rw [← mate_of_subset hM hsub hsp.mem, ← hms]
    have hm := (mem_MVerts_erase_iff hM' hsp.mem).mp hs_er
    rw [ne_eq, same_edge_iff hM' hsp.mem hm.1]
    rintro (h | h)
    · exact hm.2.1 h.symm
    · exact hm.2.2 (by rw [h, mate_mate hM' hs_er_M])
  have hwr_e : s(w, mate M w) ≠ s(r, mate M r) := by
    rw [← mate_of_subset hM hsub hsp.mem, ← hmr]
    have hm := (mem_MVerts_erase_iff hM' hsp.mem).mp hr_er
    rw [ne_eq, same_edge_iff hM' hsp.mem hm.1]
    rintro (h | h)
    · exact hm.2.1 h.symm
    · exact hm.2.2 (by rw [h, mate_mate hM' hr_er_M])
  have hsr_e : s(s, mate M s) ≠ s(r, mate M r) := by
    rw [← hms, ← hmr, ne_eq, same_edge_iff hM' hs_er_M hr_er_M]
    rintro (h | h)
    · exact hsr h
    · exact (specialA_disjoint_mates hM' hsp).1 s hs r hr h
  let base := vec6 x y z w s r
  have hbase : ∀ i < 6, base i ∈ MVerts M := by
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp [base, vec6] <;> assumption
  have hedge := edge6_inj hxy_e hxz_e hxw_e hxs_e hxr_e hyz_e hyw_e hys_e hyr_e
    hzw_e hzs_e hzr_e hws_e hwr_e hsr_e
  rcases strongAdj_matching_edges hM hS hx hr_mv hxr_e with hrx | hrx' | hx'r | hx'r'
  · refine cycle6_tagged hM hbase hedge [(0, false), (5, false), (5, true), (4, true), (4, false), (3, false)]
      (List.cons_ne_nil _ _) rfl (by simp) (by simp) ?_ hxw.symm
    exact List.isChain_cons_cons.mpr ⟨hrx, List.isChain_cons_cons.mpr ⟨mate_adj hM hr_mv,
      List.isChain_cons_cons.mpr ⟨hsr'.symm, List.isChain_cons_cons.mpr ⟨(mate_adj hM hs_mv).symm,
      List.isChain_cons_cons.mpr ⟨hws.symm, .singleton _⟩⟩⟩⟩⟩
  · refine cycle6_tagged hM hbase hedge [(0, false), (5, true), (4, true), (4, false), (3, false), (2, false)]
      (List.cons_ne_nil _ _) rfl (by simp) (by simp) ?_ hxz.symm
    exact List.isChain_cons_cons.mpr ⟨hrx', List.isChain_cons_cons.mpr ⟨hsr'.symm,
      List.isChain_cons_cons.mpr ⟨(mate_adj hM hs_mv).symm, List.isChain_cons_cons.mpr ⟨hws.symm,
      List.isChain_cons_cons.mpr ⟨hzw.symm, .singleton _⟩⟩⟩⟩⟩
  · refine cycle6_tagged hM hbase hedge [(0, false), (0, true), (5, false), (3, false), (2, false), (1, false)]
      (List.cons_ne_nil _ _) rfl (by simp) (by simp) ?_ hxy.symm
    exact List.isChain_cons_cons.mpr ⟨mate_adj hM hx, List.isChain_cons_cons.mpr ⟨hx'r,
      List.isChain_cons_cons.mpr ⟨hwr.symm, List.isChain_cons_cons.mpr ⟨hzw.symm,
      List.isChain_cons_cons.mpr ⟨hyz.symm, .singleton _⟩⟩⟩⟩⟩
  · refine cycle6_tagged hM hbase hedge [(0, false), (0, true), (5, true), (4, true), (4, false), (3, false)]
      (List.cons_ne_nil _ _) rfl (by simp) (by simp) ?_ hxw.symm
    exact List.isChain_cons_cons.mpr ⟨mate_adj hM hx, List.isChain_cons_cons.mpr ⟨hx'r',
      List.isChain_cons_cons.mpr ⟨hsr'.symm, List.isChain_cons_cons.mpr ⟨(mate_adj hM hs_mv).symm,
      List.isChain_cons_cons.mpr ⟨hws.symm, .singleton _⟩⟩⟩⟩⟩

/-- Lemma 9.1 (Claim 4.4(a)): a 4-edge fan `(x; y, z, w)` with `yz, zw ∈ E(G)` yields `C_{2k}`. -/
theorem claim44_P3 {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {k : ℕ}
    (hk : 3 ≤ k) (hM : IsMatchingSet G M) (hS : IsStrongCliqueSet G M)
    (hcard : M.card = 2 * k)
    {x y z w : V}
    (hx : x ∈ MVerts M) (hy : y ∈ MVerts M) (hz : z ∈ MVerts M) (hw : w ∈ MVerts M)
    (hxy_e : s(x, mate M x) ≠ s(y, mate M y))
    (hxz_e : s(x, mate M x) ≠ s(z, mate M z))
    (hxw_e : s(x, mate M x) ≠ s(w, mate M w))
    (hyz_e : s(y, mate M y) ≠ s(z, mate M z))
    (hyw_e : s(y, mate M y) ≠ s(w, mate M w))
    (hzw_e : s(z, mate M z) ≠ s(w, mate M w))
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hxw : G.Adj x w)
    (hyz : G.Adj y z) (hzw : G.Adj z w) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k := by
  let M1 := M.erase s(x, mate M x)
  let M2 := M1.erase s(y, mate M y)
  let M' := M2.erase s(z, mate M z)
  have hsub : M' ⊆ M := (Finset.erase_subset _ _).trans
    ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  have hM' : IsMatchingSet G M' := hM.subset hsub
  have hS' : IsStrongCliqueSet G M' := hS.subset hsub
  have hy_in1 : s(y, mate M y) ∈ M1 := Finset.mem_erase.mpr ⟨hxy_e.symm, mate_spec hy⟩
  have hz_in2 : s(z, mate M z) ∈ M2 :=
    Finset.mem_erase.mpr ⟨hyz_e.symm, Finset.mem_erase.mpr ⟨hxz_e.symm, mate_spec hz⟩⟩
  have hw_in3 : s(w, mate M w) ∈ M' :=
    Finset.mem_erase.mpr ⟨hzw_e.symm, Finset.mem_erase.mpr ⟨hyw_e.symm,
      Finset.mem_erase.mpr ⟨hxw_e.symm, mate_spec hw⟩⟩⟩
  have hcard' : M'.card = 2 * k - 3 := by
    have h1 : M1.card = M.card - 1 := Finset.card_erase_of_mem (mate_spec hx)
    have h2 : M2.card = M1.card - 1 := Finset.card_erase_of_mem hy_in1
    have h3 : M'.card = M2.card - 1 := Finset.card_erase_of_mem hz_in2
    omega
  have hw' : w ∈ MVerts M' := mem_MVerts_of_sym2_mem hw_in3
  by_cases hex : ∃ r P, IsXMPath G M' w r (2 * k - 4) P
  · obtain ⟨r, P, hP⟩ := hex
    have hr' : r ∈ MVerts M' := hP.verts_sub r hP.last_mem
    have hmr_eq : mate M' r = mate M r := mate_of_subset hM hsub hr'
    have hr_mv : r ∈ MVerts M := mem_MVerts_of_mem_subset hsub hr'
    have hr'_not : mate M r ∉ P := hmr_eq ▸ hP.end_mate_not_mem hM'
    have hP_edge_M' : ∀ v ∈ P, s(v, mate M v) ∈ M' := fun v hv => by
      have hv' := hP.verts_sub v hv
      rw [← mate_of_subset hM hsub hv']
      exact mate_spec hv'
    have hr_mem_M' : s(r, mate M r) ∈ M' := hP_edge_M' r hP.last_mem
    have hxr_e : s(x, mate M x) ≠ s(r, mate M r) := fun h =>
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr_mem_M'))).1 h.symm
    have hyr_e : s(y, mate M y) ≠ s(r, mate M r) := fun h =>
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase hr_mem_M')).1 h.symm
    have hzr_e : s(z, mate M z) ≠ s(r, mate M r) := fun h =>
      (Finset.mem_erase.mp hr_mem_M').1 h.symm
    let base := vec4 x y z r
    have hbase : ∀ i < 4, base i ∈ MVerts M := by
      intro i hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
        dsimp [base, vec4] <;> assumption
    have hedge := edge4_inj hxy_e hxz_e hxr_e hyz_e hyr_e hzr_e
    have hout : ∀ p ∈ [(0, false), (0, true), (1, false), (2, false), (3, true)],
        p.1 < 4 ∧ ((∀ v ∈ P, s(v, mate M v) ≠ s(base p.1, mate M (base p.1))) ∨
          (base p.1 = r ∧ p.2 = true)) := by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · refine ⟨by omega, Or.inl fun v hv heq => ?_⟩
        have hm := hP_edge_M' v hv
        rw [heq] at hm
        exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))).1 rfl
      · refine ⟨by omega, Or.inl fun v hv heq => ?_⟩
        have hm := hP_edge_M' v hv
        rw [heq] at hm
        exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))).1 rfl
      · refine ⟨by omega, Or.inl fun v hv heq => ?_⟩
        have hm := hP_edge_M' v hv
        rw [heq] at hm
        exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1 rfl
      · refine ⟨by omega, Or.inl fun v hv heq => ?_⟩
        have hm := hP_edge_M' v hv
        rw [heq] at hm
        exact (Finset.mem_erase.mp hm).1 rfl
      · exact ⟨by omega, Or.inr ⟨rfl, rfl⟩⟩
    have hP_len : P.length = 2 * k - 3 := by have := hP.length_eq; omega
    rcases strongAdj_matching_edges hM hS hr_mv hx hxr_e.symm with hrx | hrx' | hr'x | hr'x'
    · obtain ⟨u, p, hp, hplen⟩ := glue_tagged_tail hM hP.head_eq hP.last_eq hP.nodup hP.chain hr'_not
        hbase hedge [(0, false), (1, false), (2, false)] (List.cons_ne_nil _ _)
        (by simp only [hP_len, List.length_cons, List.length_nil]; omega) (by simp)
        (fun p hp => hout p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl <;> simp))
        (List.isChain_cons_cons.mpr ⟨by exact hxy,
          List.isChain_cons_cons.mpr ⟨by exact hyz, .singleton _⟩⟩)
        (by exact hrx) (by exact hzw)
      exact ⟨u, p, hp, by simp only [hplen, hP_len, List.length_cons, List.length_nil]; omega⟩
    · obtain ⟨u, p, hp, hplen⟩ := glue_tagged_tail hM hP.head_eq hP.last_eq hP.nodup hP.chain hr'_not
        hbase hedge [(0, true), (0, false), (2, false)] (List.cons_ne_nil _ _)
        (by simp only [hP_len, List.length_cons, List.length_nil]; omega) (by simp)
        (fun p hp => hout p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl <;> simp))
        (List.isChain_cons_cons.mpr ⟨by exact (mate_adj hM hx).symm,
          List.isChain_cons_cons.mpr ⟨by exact hxz, .singleton _⟩⟩)
        (by exact hrx') (by exact hzw)
      exact ⟨u, p, hp, by simp only [hplen, hP_len, List.length_cons, List.length_nil]; omega⟩
    · obtain ⟨u, p, hp, hplen⟩ := glue_tagged_tail hM hP.head_eq hP.last_eq hP.nodup hP.chain hr'_not
        hbase hedge [(3, true), (0, false), (2, false)] (List.cons_ne_nil _ _)
        (by simp only [hP_len, List.length_cons, List.length_nil]; omega) (by simp)
        (fun p hp => hout p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl <;> simp))
        (List.isChain_cons_cons.mpr ⟨by exact hr'x,
          List.isChain_cons_cons.mpr ⟨by exact hxz, .singleton _⟩⟩)
        (by exact mate_adj hM hr_mv) (by exact hzw)
      exact ⟨u, p, hp, by simp only [hplen, hP_len, List.length_cons, List.length_nil]; omega⟩
    · obtain ⟨u, p, hp, hplen⟩ := glue_tagged_tail hM hP.head_eq hP.last_eq hP.nodup hP.chain hr'_not
        hbase hedge [(3, true), (0, true), (0, false)] (List.cons_ne_nil _ _)
        (by simp only [hP_len, List.length_cons, List.length_nil]; omega) (by simp)
        (fun p hp => hout p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl <;> simp))
        (List.isChain_cons_cons.mpr ⟨by exact hr'x',
          List.isChain_cons_cons.mpr ⟨by exact (mate_adj hM hx).symm, .singleton _⟩⟩)
        (by exact mate_adj hM hr_mv) (by exact hxw)
      exact ⟨u, p, hp, by simp only [hplen, hP_len, List.length_cons, List.length_nil]; omega⟩
  · have hdich := xmPath_failure_cases hM' hS' (by omega) hw' (by omega) (by omega) hex
    rcases hdich with ⟨hL1, _⟩ | ⟨hL2, hsp⟩ | ⟨hL3, _⟩
    · omega
    · have hk3 : k = 3 := by omega
      subst hk3
      have hcard3 : M'.card = 3 := by omega
      simpa using claim44_P3_branch2 hM hS hx hy hz hw hxy_e hxz_e hxw_e hyz_e hyw_e hzw_e
        hxy hxz hxw hyz hzw hcard3 hsp
    · omega

/-! ### 3. Claim 4.4(b): 3-Edge Triangle & Universal Corollary 4.4 (Step 10, L2 & L4b Repaired) -/

/-- Sub-step 10.1 (Repair L4b): symmetric edge-forcing helper `G.Adj r a`. -/
private lemma claim44_part2_forces_adj {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    {k : ℕ} (hk : 3 ≤ k) (hM : IsMatchingSet G M) (hS : IsStrongCliqueSet G M)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    {a b z r : V}
    (ha : a ∈ MVerts M) (hb : b ∈ MVerts M) (hz : z ∈ MVerts M) (hr : r ∈ MVerts M)
    (hab_e : s(a, mate M a) ≠ s(b, mate M b))
    (haz_e : s(a, mate M a) ≠ s(z, mate M z))
    (har_e : s(a, mate M a) ≠ s(r, mate M r))
    (hbz_e : s(b, mate M b) ≠ s(z, mate M z))
    (hbr_e : s(b, mate M b) ≠ s(r, mate M r))
    (hzr_e : s(z, mate M z) ≠ s(r, mate M r))
    (hab : G.Adj a b) (haz : G.Adj a z) (hbz : G.Adj b z)
    {P : List V} (hP_len : P.length = 2 * k - 3)
    (hP_head : P.head? = some z) (hP_last : P.getLast? = some r)
    (hP_nd : P.Nodup) (hP_ch : P.IsChain G.Adj)
    (hP_disj : ∀ v ∈ P, s(v, mate M v) ≠ s(a, mate M a) ∧ s(v, mate M v) ≠ s(b, mate M b))
    (hr'_not : mate M r ∉ P) :
    G.Adj r a := by
  let base := vec4 a b z r
  have hbase : ∀ i < 4, base i ∈ MVerts M := by
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      dsimp [base, vec4] <;> assumption
  have hedge := edge4_inj hab_e haz_e har_e hbz_e hbr_e hzr_e
  have hout : ∀ p ∈ [(0, false), (0, true), (1, false), (3, true)],
      p.1 < 4 ∧ ((∀ v ∈ P, s(v, mate M v) ≠ s(base p.1, mate M (base p.1))) ∨
        (base p.1 = r ∧ p.2 = true)) := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨by omega, Or.inl fun v hv heq => (hP_disj v hv).1 heq⟩
    · exact ⟨by omega, Or.inl fun v hv heq => (hP_disj v hv).1 heq⟩
    · exact ⟨by omega, Or.inl fun v hv heq => (hP_disj v hv).2 heq⟩
    · exact ⟨by omega, Or.inr ⟨rfl, rfl⟩⟩
  rcases strongAdj_matching_edges hM hS hr ha har_e.symm with hra | hra' | hr'a | hr'a'
  · exact hra
  · exfalso
    obtain ⟨u, p, hp, hplen⟩ := glue_tagged_tail hM hP_head hP_last hP_nd hP_ch hr'_not
      hbase hedge [(0, true), (0, false), (1, false)] (List.cons_ne_nil _ _)
      (by simp only [hP_len, List.length_cons, List.length_nil]; omega) (by simp) (fun p hp => hout p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl <;> simp))
      (List.isChain_cons_cons.mpr ⟨by exact (mate_adj hM ha).symm,
        List.isChain_cons_cons.mpr ⟨by exact hab, .singleton _⟩⟩)
      (by exact hra') (by exact hbz)
    exact hC2k ⟨u, p, hp, by simp only [hplen, hP_len, List.length_cons, List.length_nil]; omega⟩
  · exfalso
    obtain ⟨u, p, hp, hplen⟩ := glue_tagged_tail hM hP_head hP_last hP_nd hP_ch hr'_not
      hbase hedge [(3, true), (0, false), (1, false)] (List.cons_ne_nil _ _)
      (by simp only [hP_len, List.length_cons, List.length_nil]; omega) (by simp) (fun p hp => hout p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl <;> simp))
      (List.isChain_cons_cons.mpr ⟨by exact hr'a,
        List.isChain_cons_cons.mpr ⟨by exact hab, .singleton _⟩⟩)
      (by exact mate_adj hM hr) (by exact hbz)
    exact hC2k ⟨u, p, hp, by simp only [hplen, hP_len, List.length_cons, List.length_nil]; omega⟩
  · exfalso
    obtain ⟨u, p, hp, hplen⟩ := glue_tagged_tail hM hP_head hP_last hP_nd hP_ch hr'_not
      hbase hedge [(3, true), (0, true), (0, false)] (List.cons_ne_nil _ _)
      (by simp only [hP_len, List.length_cons, List.length_nil]; omega) (by simp) (fun p hp => hout p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl <;> simp))
      (List.isChain_cons_cons.mpr ⟨by exact hr'a',
        List.isChain_cons_cons.mpr ⟨by exact (mate_adj hM ha).symm, .singleton _⟩⟩)
      (by exact mate_adj hM hr) (by exact haz)
    exact hC2k ⟨u, p, hp, by simp only [hplen, hP_len, List.length_cons, List.length_nil]; omega⟩

/-- Lemma 10.2 (Claim 4.4(b)): a triangle `(x, y, z)` on 3 distinct edges of `M` yields `C_{2k}`. -/
theorem claim44_triangle {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {k : ℕ}
    (hk : 3 ≤ k) (hM : IsMatchingSet G M) (hS : IsStrongCliqueSet G M)
    (hcard : M.card = 2 * k)
    {x y z : V}
    (hx : x ∈ MVerts M) (hy : y ∈ MVerts M) (hz : z ∈ MVerts M)
    (hxy_e : s(x, mate M x) ≠ s(y, mate M y))
    (hxz_e : s(x, mate M x) ≠ s(z, mate M z))
    (hyz_e : s(y, mate M y) ≠ s(z, mate M z))
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k := by
  by_contra hC2k
  let M1 := M.erase s(x, mate M x)
  let M' := M1.erase s(y, mate M y)
  have hsub : M' ⊆ M := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hM' : IsMatchingSet G M' := hM.subset hsub
  have hS' : IsStrongCliqueSet G M' := hS.subset hsub
  have hy_in1 : s(y, mate M y) ∈ M1 := Finset.mem_erase.mpr ⟨hxy_e.symm, mate_spec hy⟩
  have hz_in2 : s(z, mate M z) ∈ M' :=
    Finset.mem_erase.mpr ⟨hyz_e.symm, Finset.mem_erase.mpr ⟨hxz_e.symm, mate_spec hz⟩⟩
  have hcard' : M'.card = 2 * k - 2 := by
    have h1 : M1.card = M.card - 1 := Finset.card_erase_of_mem (mate_spec hx)
    have h2 : M'.card = M1.card - 1 := Finset.card_erase_of_mem hy_in1
    omega
  have hz' : z ∈ MVerts M' := mem_MVerts_of_sym2_mem hz_in2
  by_cases hex : ∃ r P, IsXMPath G M' z r (2 * k - 4) P
  · obtain ⟨r, P, hP⟩ := hex
    have hr' : r ∈ MVerts M' := hP.verts_sub r hP.last_mem
    have hmr_eq : mate M' r = mate M r := mate_of_subset hM hsub hr'
    have hmz_eq : mate M' z = mate M z := mate_of_subset hM hsub hz'
    have hr_mv : r ∈ MVerts M := mem_MVerts_of_mem_subset hsub hr'
    have hr'_not : mate M r ∉ P := hmr_eq ▸ hP.end_mate_not_mem hM'
    have hP_edge_M' : ∀ v ∈ P, s(v, mate M v) ∈ M' := fun v hv => by
      have hv' := hP.verts_sub v hv
      rw [← mate_of_subset hM hsub hv']
      exact mate_spec hv'
    have hP_disj : ∀ v ∈ P, s(v, mate M v) ≠ s(x, mate M x) ∧ s(v, mate M v) ≠ s(y, mate M y) := by
      intro v hv
      have hm := hP_edge_M' v hv
      simp only [M', M1, Finset.mem_erase] at hm
      exact ⟨hm.2.1, hm.1⟩
    have hxr_e : s(x, mate M x) ≠ s(r, mate M r) := (hP_disj r hP.last_mem).1.symm
    have hyr_e : s(y, mate M y) ≠ s(r, mate M r) := (hP_disj r hP.last_mem).2.symm
    have hzr_e : s(z, mate M z) ≠ s(r, mate M r) := by
      rw [← hmz_eq, ← hmr_eq]
      exact (hP.end_edge_ne_start_edge hM').symm
    have hP_len : P.length = 2 * k - 3 := by have := hP.length_eq; omega
    have hrx := claim44_part2_forces_adj hk hM hS hC2k hx hy hz hr_mv hxy_e hxz_e hxr_e hyz_e hyr_e hzr_e
      hxy hxz hyz hP_len hP.head_eq hP.last_eq hP.nodup hP.chain hP_disj hr'_not
    have hP_disj' : ∀ v ∈ P, s(v, mate M v) ≠ s(y, mate M y) ∧ s(v, mate M v) ≠ s(x, mate M x) :=
      fun v hv => ⟨(hP_disj v hv).2, (hP_disj v hv).1⟩
    have hry := claim44_part2_forces_adj hk hM hS hC2k hy hx hz hr_mv hxy_e.symm hyz_e hyr_e hxz_e hxr_e hzr_e
      hxy.symm hyz hxz hP_len hP.head_eq hP.last_eq hP.nodup hP.chain hP_disj' hr'_not
    exact hC2k (claim44_P3 hk hM hS hcard hx hr_mv hy hz hxr_e hxy_e hxz_e hyr_e.symm hzr_e.symm hyz_e
      hrx.symm hxy hxz hry hyz)
  · have hdich := xmPath_failure_cases hM' hS' (by omega) hz' (by omega) (by omega) hex
    rcases hdich with ⟨hL1, _⟩ | ⟨hL2, hsp⟩ | ⟨hL3, _⟩
    · omega
    · have hk3 : k = 3 := by omega
      subst hk3
      exact hC2k (special_card4_has_C6 hM' (by omega) hsp)
    · omega

/-- Corollary 10.3 (Universal Claim 4.4, Defect L2 fixed): for every `x` and every valid
    `x`-transversal `W`, if `W` is not independent, `G` contains a `C_{2k}`. -/
theorem claim44_transversal_indep {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {k : ℕ}
    (hk : 3 ≤ k) (hM : IsMatchingSet G M) (hS : IsStrongCliqueSet G M)
    (hcard : M.card = 2 * k)
    {x : V} (hx : x ∈ MVerts M) {W : Finset V} (hW : IsTransversal G M x W)
    (hdep : ∃ y ∈ W, ∃ z ∈ W, G.Adj y z) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k := by
  obtain ⟨y, hy, z, hz, hyz⟩ := hdep
  have hyz_ne : y ≠ z := G.ne_of_adj hyz
  have hy_mv : y ∈ MVerts M := ((mem_MVerts_erase_iff hM hx).mp (hW.1 y hy).1).1
  have hz_mv : z ∈ MVerts M := ((mem_MVerts_erase_iff hM hx).mp (hW.1 z hz).1).1
  have hxy_e : s(x, mate M x) ≠ s(y, mate M y) := edge_ne_of_mem_MVerts_erase hM hx (hW.1 y hy).1
  have hxz_e : s(x, mate M x) ≠ s(z, mate M z) := edge_ne_of_mem_MVerts_erase hM hx (hW.1 z hz).1
  have hyz_e : s(y, mate M y) ≠ s(z, mate M z) := fun h => hyz_ne (hW.2 y hy z hz h)
  exact claim44_triangle hk hM hS hcard hx hy_mv hz_mv hxy_e hxz_e hyz_e
    (hW.1 y hy).2 (hW.1 z hz).2 hyz


end

end KGen.CCKP43M
