import MathProofs.StrongCliqueBound.KGLow.Woodall_VineCore
import MathProofs.StrongCliqueBound.KGLow.Woodall_VineAlt

/-!
  #4f `KGLow.Woodall_Vine`: Cycle assembly (`openWalkRev_props`, `close_vine_cycle`) and
  **Lemma W4 (`two_connected_path_endpoint_cycle`)** (`PROOF_R1.md` §2.5).
-/

namespace KGLow

open SimpleGraph

section

private lemma openWalkRev_props {W : Type*} {F : SimpleGraph W} {u v : W} {L : List W}
    (hw : IsOpenWalk F u v L) (hnd : L.Nodup) (hv : v ∉ L) (hne : L ≠ []) :
    IsOpenWalk F v u (v :: L.tail.reverse) ∧ (v :: L.tail.reverse).Nodup ∧
      (v :: L.tail.reverse).length = L.length ∧
      ∀ z ∈ (v :: L.tail.reverse), z = v ∨ (z ∈ L ∧ z ≠ u) := by
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  rcases hw with ⟨hc, ⟨hnil, _⟩ | ⟨_, hh, hl⟩⟩
  · exact absurd hnil (List.cons_ne_nil _ _)
  · have hux : x = u := hh
    subst hux
    have hfull : ((x :: t) ++ [v]).IsChain F.Adj :=
      hc.append (List.isChain_singleton _) fun a ha b hb => by
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.mem_some_iff] at ha
        rw [List.head?_cons, Option.mem_some_iff] at hb
        subst ha; subst hb; exact hl
    have hrev := isChain_reverse_symm F hfull
    have hrev_eq : ((x :: t) ++ [v]).reverse = (v :: t.reverse) ++ [x] := by
      simp [List.reverse_append, List.reverse_cons]
    rw [hrev_eq] at hrev
    have hdrop := hrev.dropLast
    rw [List.dropLast_concat] at hdrop
    have hne_r : (v :: t.reverse) ≠ [] := List.cons_ne_nil _ _
    have hadj : F.Adj ((v :: t.reverse).getLast hne_r) x := by
      have hlast := List.isChain_iff_getElem.mp hrev ((v :: t.reverse).length - 1) (by simp)
      rw [List.getLast_eq_getElem hne_r]
      have hg1 : ((v :: t.reverse) ++ [x])[(v :: t.reverse).length - 1]'(by simp) =
          (v :: t.reverse)[(v :: t.reverse).length - 1] := List.getElem_append_left (by simp)
      have hg2 : ((v :: t.reverse) ++ [x])[(v :: t.reverse).length - 1 + 1]'(by simp) = x := by
        have hpeq : ((v :: t.reverse) ++ [x])[(v :: t.reverse).length - 1 + 1]'(by simp) =
            ((v :: t.reverse) ++ [x])[(v :: t.reverse).length]'(by simp) := by congr 1
        rw [hpeq, List.getElem_append_right (le_refl _)]; simp
      rw [hg1, hg2] at hlast; exact hlast
    have hx_nmem : x ∉ t := (List.nodup_cons.mp hnd).1
    have hv_nmem : v ∉ t.reverse := fun h => hv (List.mem_cons_of_mem x (List.mem_reverse.mp h))
    refine ⟨⟨hdrop, Or.inr ⟨hne_r, rfl, hadj⟩⟩,
      List.nodup_cons.mpr ⟨hv_nmem, List.nodup_reverse.mpr (List.nodup_cons.mp hnd).2⟩, by simp, fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact Or.inl rfl
    · have hzt : z ∈ t := List.mem_reverse.mp hz'
      exact Or.inr ⟨List.mem_cons_of_mem x hzt, fun hEq => hx_nmem (hEq ▸ hzt)⟩

/-- Assemble `L_L ++ L_2 ++ L_3 ++ L_4` uniformly in both parities of vine length `t`. -/
private lemma close_vine_cycle {W : Type*} {F : SimpleGraph W} {P : List W} (hP : IsPathList F P)
    {vs : List (PPath F P)} {r ℓ a₀ midIdx endIdx s₁ s₂ : ℕ}
    (hrℓ : r ≤ ℓ) (ha₀_lt : a₀ < P.length) (hmid_lt : midIdx < P.length) (hend_lt : endIdx < P.length)
    (hℓ_mid : ℓ ≤ midIdx) (hℓ_end : ℓ ≤ endIdx) (hs12_3 : 3 ≤ s₁ + s₂)
    {L_L L₁ L₂ L₃ : List W}
    (hwL : IsOpenWalk F (P[a₀]'ha₀_lt) (P[r]'(by omega)) L_L) (hndL : L_L.Nodup) (hlenL : s₁ ≤ L_L.length)
    (hmemL : ∀ z ∈ L_L, ∃ j, ∃ _ : j < P.length, j < r ∧ z = P[j])
    (hw1 : IsOpenWalk F (P[a₀]'ha₀_lt) (P[endIdx]'hend_lt) L₁) (hnd1 : L₁.Nodup) (hne1 : L₁ ≠ [])
    (hnend1 : P[endIdx]'hend_lt ∉ L₁)
    (h1_bd : ∀ z ∈ L₁, (∃ m, ∃ _ : m < vs.length, z ∈ vs[m].int) ∨ (∃ j, ∃ _ : j < P.length, z = P[j] ∧ j < ℓ))
    (h1_tail : ∀ z ∈ L₁, z ≠ P[a₀]'ha₀_lt →
      (∃ m, ∃ _ : m < vs.length, z ∈ vs[m].int) ∨ (∃ j, ∃ _ : j < P.length, z = P[j] ∧ r ≤ j ∧ j < ℓ))
    (hw2 : IsOpenWalk F (P[r]'(by omega)) (P[midIdx]'hmid_lt) L₂) (hnd2 : L₂.Nodup)
    (h2_bd : ∀ z ∈ L₂, (∃ m, ∃ _ : m < vs.length, z ∈ vs[m].int) ∨
      (∃ j, ∃ _ : j < P.length, z = P[j] ∧ r ≤ j ∧ j < ℓ))
    (h12_disj : ∀ z₁ ∈ L₁, z₁ ∉ L₂)
    (hw3 : IsOpenWalk F (P[midIdx]'hmid_lt) (P[endIdx]'hend_lt) L₃) (hnd3 : L₃.Nodup) (hlen3 : s₂ ≤ L₃.length)
    (h3_bd : ∀ z ∈ L₃, ∃ j, ∃ _ : j < P.length, ℓ ≤ j ∧ j ≠ endIdx ∧ z = P[j]) :
    ∃ C : List W, IsCycleList F C ∧ s₁ + s₂ ≤ C.length := by
  obtain ⟨hw4, hnd4, _, hmem4⟩ := openWalkRev_props hw1 hnd1 hnend1 hne1
  let L₄ := P[endIdx]'hend_lt :: L₁.tail.reverse
  let C := (L_L ++ L₂) ++ (L₃ ++ L₄)
  have hwC : IsOpenWalk F (P[a₀]'ha₀_lt) (P[a₀]'ha₀_lt) C :=
    isOpenWalk_append (isOpenWalk_append hwL hw2) (isOpenWalk_append hw3 hw4)
  have hnd_L2 : (L_L ++ L₂).Nodup := by
    rw [List.nodup_append]
    refine ⟨hndL, hnd2, fun z₁ hzL z₂ hz2 hEq => ?_⟩
    rw [hEq] at hzL
    rcases hmemL _ hzL with ⟨j₁, hj₁, hj₁r, rfl⟩
    rcases h2_bd _ hz2 with ⟨m, _, hzm⟩ | ⟨j₂, _, hEq', hrj₂, _⟩
    · exact vs[m].hint_out _ hzm (List.getElem_mem hj₁)
    · have := (hP.2.1.getElem_inj_iff).mp hEq'; omega
  have hnd_34 : (L₃ ++ L₄).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd3, hnd4, fun z₁ hz3 z₂ hz4 hEq => ?_⟩
    rw [hEq] at hz3
    rcases h3_bd z₂ hz3 with ⟨j₁, hj₁, hj₁ℓ, hj₁e, rfl⟩
    rcases hmem4 _ hz4 with hEqe | ⟨hz1, _⟩
    · exact hj₁e ((hP.2.1.getElem_inj_iff).mp hEqe)
    · rcases h1_bd _ hz1 with ⟨m, _, hzm⟩ | ⟨j₂, _, hEq', hj₂ℓ⟩
      · exact vs[m].hint_out _ hzm (List.getElem_mem hj₁)
      · have := (hP.2.1.getElem_inj_iff).mp hEq'; omega
  have hndC : C.Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd_L2, hnd_34, fun z₁ hz12 z₂ hz34 hEq => ?_⟩
    rw [hEq] at hz12
    rcases List.mem_append.mp hz34 with hz3 | hz4
    · rcases h3_bd z₂ hz3 with ⟨j, hj, hjℓ, _, rfl⟩
      rcases List.mem_append.mp hz12 with hzL | hz2
      · rcases hmemL _ hzL with ⟨j', _, hj'r, hEq'⟩
        have := (hP.2.1.getElem_inj_iff).mp hEq'; omega
      · rcases h2_bd _ hz2 with ⟨m, _, hzm⟩ | ⟨j', _, hEq', _, hj'ℓ⟩
        · exact vs[m].hint_out _ hzm (List.getElem_mem hj)
        · have := (hP.2.1.getElem_inj_iff).mp hEq'; omega
    · rcases hmem4 z₂ hz4 with rfl | ⟨hz1, hne0⟩
      · rcases List.mem_append.mp hz12 with hzL | hz2
        · rcases hmemL _ hzL with ⟨j', _, hj'r, hEq'⟩
          have := (hP.2.1.getElem_inj_iff).mp hEq'; omega
        · rcases h2_bd _ hz2 with ⟨m, _, hzm⟩ | ⟨j', _, hEq', _, hj'ℓ⟩
          · exact vs[m].hint_out _ hzm (List.getElem_mem hend_lt)
          · have := (hP.2.1.getElem_inj_iff).mp hEq'; omega
      · rcases List.mem_append.mp hz12 with hzL | hz2
        · rcases hmemL _ hzL with ⟨j₁, hj₁, hj₁r, rfl⟩
          rcases h1_tail _ hz1 hne0 with ⟨m, _, hzm⟩ | ⟨j₂, _, hEq', hrj₂, _⟩
          · exact vs[m].hint_out _ hzm (List.getElem_mem hj₁)
          · have := (hP.2.1.getElem_inj_iff).mp hEq'; omega
        · exact h12_disj z₂ hz1 hz2
  have hlenC : s₁ + s₂ ≤ C.length := by
    simp only [C, List.length_append]; omega
  exact ⟨C, isCycleList_of_isOpenWalk_self hwC hndC (by omega), hlenC⟩

/-- **Lemma W4 (2-Connected Path-Endpoint Cycle Theorem):** if `F` is 2-connected and `P` is a simple
path with `|P| ≥ 3`, neighbors `S₁ ⊆ {1..|P|-1}` of `P[0]` and `S₂ ⊆ {0..|P|-2}` of `P[|P|-1]`,
then `F` contains a simple cycle of length at least `min |P| (|S₁| + |S₂|)`. -/
theorem two_connected_path_endpoint_cycle {W : Type*} [Fintype W] {F : SimpleGraph W}
    (h2 : IsTwoConnected F) {P : List W} (hP : IsPathList F P) (hlen3 : 3 ≤ P.length)
    {S₁ S₂ : Finset ℕ}
    (hS₁_sub : ∀ i ∈ S₁, 1 ≤ i ∧ i < P.length)
    (hS₁_adj : ∀ i (hi : i ∈ S₁), F.Adj (P[0]'(by omega)) (P[i]'(hS₁_sub i hi).2))
    (hS₂_sub : ∀ j ∈ S₂, j + 1 < P.length)
    (hS₂_adj : ∀ j (hj : j ∈ S₂),
      F.Adj (P[P.length - 1]'(by omega)) (P[j]'(Nat.lt_of_succ_lt (hS₂_sub j hj)))) :
    ∃ L : List W, IsCycleList F L ∧ min P.length (S₁.card + S₂.card) ≤ L.length := by
  let S₁' := insert 1 S₁
  let S₂' := insert (P.length - 2) S₂
  have hS₁'_ne : S₁'.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  have hS₂'_ne : S₂'.Nonempty := ⟨P.length - 2, Finset.mem_insert_self _ _⟩
  have hS₁'_sub : ∀ i ∈ S₁', 1 ≤ i ∧ i < P.length := fun i hi => by
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · omega
    · exact hS₁_sub i hi'
  have hS₁'_adj : ∀ i (hi : i ∈ S₁'), F.Adj (P[0]'(by omega)) (P[i]'(hS₁'_sub i hi).2) := fun i hi => by
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact List.isChain_iff_getElem.mp hP.2.2 0 (by omega)
    · exact hS₁_adj i hi'
  have hS₂'_sub : ∀ j ∈ S₂', j + 1 < P.length := fun j hj => by
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · omega
    · exact hS₂_sub j hj'
  have hS₂'_adj : ∀ j (hj : j ∈ S₂'),
      F.Adj (P[P.length - 1]'(by omega)) (P[j]'(Nat.lt_of_succ_lt (hS₂'_sub j hj))) := fun j hj => by
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · have h1 := (List.isChain_iff_getElem.mp hP.2.2 (P.length - 2) (by omega)).symm
      have hpeq : P[P.length - 2 + 1]'(by omega) = P[P.length - 1]'(by omega) := by congr 1; omega
      exact hpeq ▸ h1
    · exact hS₂_adj j hj'
  have hcard_le : min P.length (S₁.card + S₂.card) ≤ min P.length (S₁'.card + S₂'.card) :=
    min_le_min le_rfl (Nat.add_le_add (Finset.card_le_card (Finset.subset_insert _ _))
      (Finset.card_le_card (Finset.subset_insert _ _)))
  let r := S₁'.max' hS₁'_ne
  let ℓ := S₂'.min' hS₂'_ne
  have hr_mem : r ∈ S₁' := Finset.max'_mem S₁' hS₁'_ne
  have hℓ_mem : ℓ ∈ S₂' := Finset.min'_mem S₂' hS₂'_ne
  by_cases hbd : r = P.length - 1 ∨ ℓ = 0 ∨ S₁'.card ≤ 1 ∨ S₂'.card ≤ 1
  · obtain ⟨L, hL, hlen⟩ := two_connected_boundary_cycle h2 hP hlen3 hS₁'_ne hS₂'_ne
      hS₁'_sub hS₁'_adj hS₂'_sub hS₂'_adj hbd
    exact ⟨L, hL, hcard_le.trans hlen⟩
  · push Not at hbd
    have hr_lt : r < P.length - 1 := Nat.lt_of_le_of_ne (by have := (hS₁'_sub r hr_mem).2; omega) hbd.1
    have hℓ_lo : 1 ≤ ℓ := Nat.pos_of_ne_zero hbd.2.1
    by_cases hover : ℓ < r
    · obtain ⟨L, hL, hlen⟩ := two_connected_caseB hP hlen3 hS₁'_ne hS₂'_ne
        hS₁'_sub hS₁'_adj hS₂'_sub hS₂'_adj hr_lt hℓ_lo hover
      exact ⟨L, hL, hcard_le.trans hlen⟩
    · have hrℓ : r ≤ ℓ := Nat.le_of_not_lt hover
      have hr1 : 1 ≤ r := (hS₁'_sub r hr_mem).1
      have hℓ_hi : ℓ + 2 < P.length := by
        by_contra hge
        have hsub : S₂' ⊆ {P.length - 2} := fun j hj => Finset.mem_singleton.mpr (by
          have := hS₂'_sub j hj; have := Finset.min'_le S₂' j hj; omega)
        have := Finset.card_le_card hsub; simp at this; omega
      obtain ⟨vs, hV, hns, htight, hmono, hdisj⟩ := exists_min_vine h2 hP hr1 hrℓ hℓ_hi
      have hne_vs : vs ≠ [] := List.ne_nil_of_length_pos hV.1
      have hlen_pos : 0 < vs.length := hV.1
      have hlast_lt : vs.length - 1 < vs.length := Nat.sub_lt hlen_pos Nat.one_pos
      let a₀ := (vs[0]'hlen_pos).a
      let bt := (vs[vs.length - 1]'hlast_lt).b
      have ha₀_r : a₀ < r := by simpa [a₀, List.head_eq_getElem_zero] using hV.2.1 hne_vs
      have hℓ_bt : ℓ < bt := by simpa [bt, List.getLast_eq_getElem hne_vs] using hV.2.2.1 hne_vs
      have hbt_lt : bt < P.length := (vs[vs.length - 1]'hlast_lt).hb_lt
      have ha₀_lt : a₀ < P.length := by omega
      have hS₁_fan : ∀ i ∈ S₁', 1 ≤ i ∧ i ≤ r := fun i hi => ⟨(hS₁'_sub i hi).1, Finset.le_max' S₁' i hi⟩
      obtain ⟨L_L, hwL, hndL, hmemL, hlenL⟩ :=
        exists_fan_path hP (r := r) (a := a₀) (by omega) ha₀_r hS₁_fan hr_mem hS₁'_adj
      have hS₂_fan : ∀ j ∈ S₂', ℓ ≤ j ∧ j + 1 < P.length :=
        fun j hj => ⟨Finset.min'_le S₂' j hj, hS₂'_sub j hj⟩
      obtain ⟨L_Rrev, hwRrev, hndRrev, hmemRrev, hlenRrev⟩ :=
        exists_fan_path_right hP (ℓ := ℓ) (bt := bt) hℓ_bt hbt_lt hS₂_fan hℓ_mem hS₂'_adj
      have hL_Rrev_ne : L_Rrev ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hnℓ_Rrev : P[ℓ]'(by omega) ∉ L_Rrev := fun h => by
        rcases hmemRrev _ h with ⟨j, _, hjℓ, hEq⟩
        have := (hP.2.1.getElem_inj_iff).mp hEq; omega
      obtain ⟨hs1, he1, hw1, hnd1, _⟩ :=
        altWalk_spec hP hV hrℓ (by omega) hns htight hmono hdisj 0 (Nat.zero_le _)
      obtain ⟨hs2, he2, hw2, hnd2, _⟩ :=
        altWalk_spec hP hV hrℓ (by omega) hns htight hmono hdisj 1 hV.1
      obtain ⟨hL₁_ne, h1_bd, h2_bd, h1_tail, h12_disj⟩ :=
        altWalk_pair_props hP hV hrℓ (by omega) hns htight hmono hdisj
      have h_no_L1 : ∀ {k₀} (hk₀ : k₀ < P.length), ℓ ≤ k₀ → P[k₀] ∉ altWalk P vs r ℓ 0 := by
        intro k₀ hk₀ hℓk₀ hmem
        rcases h1_bd _ hmem with ⟨m, hm_lt, hzm⟩ | ⟨j, _, hEq, hjℓ⟩
        · exact vs[m].hint_out _ hzm (List.getElem_mem hk₀)
        · have := (hP.2.1.getElem_inj_iff).mp hEq; omega
      have h_alt0 : altStart vs r 0 = a₀ := by
        rw [altStart, ite_eq_left rfl, dite_eq_left hlen_pos]
      have h_alt1 : altStart vs r 1 = r := by
        rw [altStart, ite_eq_right Nat.one_ne_zero, ite_eq_left rfl]
      by_cases hpar : vs.length % 2 = 1
      · have he1_eq : altEnd vs ℓ 0 = bt := by
          have hc : (vs.length - 0) % 2 = 1 ∧ 0 < vs.length := ⟨by omega, hlen_pos⟩
          rw [altEnd, dite_eq_left hc]
        have he2_eq : altEnd vs ℓ 1 = ℓ := by
          have hnot : ¬ ((vs.length - 1) % 2 = 1 ∧ 1 < vs.length) := by omega
          rw [altEnd, dite_eq_right hnot]
        have hw1' : IsOpenWalk F (P[a₀]'ha₀_lt) (P[bt]'hbt_lt) (altWalk P vs r ℓ 0) :=
          isOpenWalk_congr_ends (by congr 1) (by congr 1) hw1
        have hw2' : IsOpenWalk F (P[r]'(by omega)) (P[ℓ]'(by omega)) (altWalk P vs r ℓ 1) :=
          isOpenWalk_congr_ends (by congr 1) (by congr 1) hw2
        obtain ⟨hw3, hnd3, hlen3_eq, hmem3⟩ := openWalkRev_props hwRrev hndRrev hnℓ_Rrev hL_Rrev_ne
        have h3_bd : ∀ z ∈ (P[ℓ]'(by omega) :: L_Rrev.tail.reverse),
            ∃ j, ∃ _ : j < P.length, ℓ ≤ j ∧ j ≠ bt ∧ z = P[j] := fun z hz => by
          rcases hmem3 z hz with rfl | ⟨hzR, hne_bt⟩
          · exact ⟨ℓ, by omega, le_rfl, by omega, rfl⟩
          · rcases hmemRrev z hzR with ⟨j, hj, hjℓ, rfl⟩
            exact ⟨j, hj, by omega, fun hEq => hne_bt (by subst hEq; rfl), rfl⟩
        obtain ⟨C, hC, hClen⟩ := close_vine_cycle hP (s₁ := S₁'.card) (s₂ := S₂'.card)
          hrℓ ha₀_lt (by omega) hbt_lt le_rfl (by omega)
          (by omega) hwL hndL hlenL hmemL hw1' hnd1 hL₁_ne (h_no_L1 hbt_lt (by omega)) h1_bd h1_tail
          hw2' hnd2 h2_bd h12_disj hw3 hnd3 (by omega) h3_bd
        exact ⟨C, hC, hcard_le.trans ((min_le_right _ _).trans hClen)⟩
      · have h2le : 2 ≤ vs.length := by have := hV.1; omega
        have he1_eq : altEnd vs ℓ 0 = ℓ := by
          have hnot : ¬ ((vs.length - 0) % 2 = 1 ∧ 0 < vs.length) := by omega
          rw [altEnd, dite_eq_right hnot]
        have he2_eq : altEnd vs ℓ 1 = bt := by
          have hc : (vs.length - 1) % 2 = 1 ∧ 1 < vs.length := ⟨by omega, h2le⟩
          rw [altEnd, dite_eq_left hc]
        have hw1' : IsOpenWalk F (P[a₀]'ha₀_lt) (P[ℓ]'(by omega)) (altWalk P vs r ℓ 0) :=
          isOpenWalk_congr_ends (by congr 1) (by congr 1) hw1
        have hw2' : IsOpenWalk F (P[r]'(by omega)) (P[bt]'hbt_lt) (altWalk P vs r ℓ 1) :=
          isOpenWalk_congr_ends (by congr 1) (by congr 1) hw2
        have h3_bd : ∀ z ∈ L_Rrev, ∃ j, ∃ _ : j < P.length, ℓ ≤ j ∧ j ≠ ℓ ∧ z = P[j] :=
          fun z hz => by
            rcases hmemRrev z hz with ⟨j, hj, hjℓ, hzj⟩
            exact ⟨j, hj, by omega, by omega, hzj⟩
        obtain ⟨C, hC, hClen⟩ := close_vine_cycle hP (s₁ := S₁'.card) (s₂ := S₂'.card)
          hrℓ ha₀_lt hbt_lt (by omega) hℓ_bt.le le_rfl
          (by omega) hwL hndL hlenL hmemL hw1' hnd1 hL₁_ne (h_no_L1 (by omega) le_rfl) h1_bd h1_tail
          hw2' hnd2 h2_bd h12_disj hwRrev hndRrev hlenRrev h3_bd
        exact ⟨C, hC, hcard_le.trans ((min_le_right _ _).trans hClen)⟩

end

end KGLow
