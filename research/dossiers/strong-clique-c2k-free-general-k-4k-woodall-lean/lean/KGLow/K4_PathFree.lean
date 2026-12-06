module

public import KGLow.K4_PathSplit

/-!
  #13b `KGLow.K4_PathFree`: **Lemma 9.2** (`two_mul_card_edges_le_of_no_path`:
  for `ℓ ≥ 2`, every `P_ℓ`-free finite simple graph `J` satisfies `2|E(J)| ≤ (ℓ - 2)|V(J)|`),
  pure Mathlib (`PROOF_R1.md` §9.2, **E3** uniform splice).
-/

namespace KGLow

open SimpleGraph

@[expose] public section

private lemma longest_path_cycle_splice {W : Type*} [Fintype W] [DecidableEq W]
    (J : SimpleGraph W) [DecidableRel J.Adj] {p : ℕ} (hp2 : 2 ≤ p)
    (P : List W) (hP : IsSimplePathList J P) (hP_len : P.length = p)
    (hnbr0 : ∀ w ∈ J.neighborFinset (P[0]'(by omega)), w ∈ P)
    (hnbrE : ∀ w ∈ J.neighborFinset (P[p - 1]'(by omega)), w ∈ P)
    (hdeg_sum : p ≤ J.degree (P[0]'(by omega)) + J.degree (P[p - 1]'(by omega))) :
    ∃ C : List W, List.Perm C P ∧ C.IsChain J.Adj ∧
      ∀ (hC : C ≠ []), J.Adj (C.getLast hC) (C.head hC) := by
  have hneP : P ≠ [] := List.ne_nil_of_length_pos hP.1
  by_cases hpc : J.Adj (P[p - 1]'(by omega)) (P[0]'(by omega))
  · exact ⟨P, List.Perm.refl P, hP.2.2, fun hC => by
      rw [List.getLast_eq_getElem hC, List.head_eq_getElem_zero hC]
      simpa [hP_len] using hpc⟩
  · let A : Finset (Fin p) :=
      Finset.univ.filter fun i : Fin p => 0 < i.1 ∧ J.Adj (P[0]'(by omega)) (P[i.1]'(by omega))
    let B0 : Finset (Fin p) :=
      Finset.univ.filter fun j : Fin p => j.1 + 1 < p ∧ J.Adj (P[p - 1]'(by omega)) (P[j.1]'(by omega))
    let sh : Fin p → Fin p := fun j => ⟨(j.1 + 1) % p, Nat.mod_lt _ (by omega)⟩
    let B := B0.image sh
    have hA_card : J.degree (P[0]'(by omega)) ≤ A.card := by
      rw [← J.card_neighborFinset_eq_degree]
      have hsurj : J.neighborFinset (P[0]'(by omega)) ⊆
          A.image (fun i : Fin p => P[i.1]'(by omega)) := by
        intro w hw
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hnbr0 w hw)
        have hi0 : 0 < i := Nat.pos_of_ne_zero fun h => by
          subst h; exact J.loopless.irrefl _ ((J.mem_neighborFinset _ _).mp hw)
        exact Finset.mem_image.mpr ⟨⟨i, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0, (J.mem_neighborFinset _ _).mp hw⟩, rfl⟩
      exact le_trans (Finset.card_le_card hsurj) Finset.card_image_le
    have hA_sub : A ⊆ Finset.univ.filter fun i : Fin p => 0 < i.1 := by
      intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩
    have hB_card : B.card = B0.card := Finset.card_image_of_injOn fun j₁ hj₁ j₂ hj₂ heq => by
      have hj₁' := (Finset.mem_filter.mp (Finset.mem_coe.mp hj₁)).2.1
      have hj₂' := (Finset.mem_filter.mp (Finset.mem_coe.mp hj₂)).2.1
      have hv := congrArg Fin.val heq
      dsimp [sh] at hv
      rw [Nat.mod_eq_of_lt hj₁', Nat.mod_eq_of_lt hj₂'] at hv
      exact Fin.ext (by omega)
    have hB0_card : J.degree (P[p - 1]'(by omega)) ≤ B0.card := by
      rw [← J.card_neighborFinset_eq_degree]
      have hsurj : J.neighborFinset (P[p - 1]'(by omega)) ⊆
          B0.image (fun j : Fin p => P[j.1]'(by omega)) := by
        intro w hw
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (hnbrE w hw)
        have hj_ne : j ≠ p - 1 := fun h => by
          subst h; exact J.loopless.irrefl _ ((J.mem_neighborFinset _ _).mp hw)
        have hj_lt : j + 1 < p := by omega
        exact Finset.mem_image.mpr ⟨⟨j, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_lt, (J.mem_neighborFinset _ _).mp hw⟩, rfl⟩
      exact le_trans (Finset.card_le_card hsurj) Finset.card_image_le
    have hB_sub : B ⊆ Finset.univ.filter fun i : Fin p => 0 < i.1 := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      have hj1 := (Finset.mem_filter.mp hj).2.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [sh]; rw [Nat.mod_eq_of_lt hj1]; omega⟩
    have hpos_card : (Finset.univ.filter fun i : Fin p => 0 < i.1).card ≤ p - 1 := by
      have hsub : Finset.univ.filter (fun i : Fin p => 0 < i.1) ⊆ Finset.univ.erase ⟨0, by omega⟩ :=
        fun i hi => Finset.mem_erase.mpr ⟨fun h => by subst h; simp at hi, Finset.mem_univ _⟩
      have := Finset.card_le_card hsub
      rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
    have hndisj : ¬ Disjoint A B := by
      intro hdisj
      have hu := Finset.card_le_card (Finset.union_subset hA_sub hB_sub)
      rw [Finset.card_union_of_disjoint hdisj, hB_card] at hu
      omega
    rw [Finset.not_disjoint_iff] at hndisj
    obtain ⟨i, hiA, hiB⟩ := hndisj
    have hi_pos : 0 < i.1 := (Finset.mem_filter.mp hiA).2.1
    have hadj_join : J.Adj (P[0]'(by omega)) (P[i.1]'(by omega)) := (Finset.mem_filter.mp hiA).2.2
    obtain ⟨j, hjB0, hij⟩ := Finset.mem_image.mp hiB
    have hj_lt : j.1 + 1 < p := (Finset.mem_filter.mp hjB0).2.1
    have hj_val : j.1 + 1 = i.1 := by
      have hv := congrArg Fin.val hij
      dsimp [sh] at hv; rw [Nat.mod_eq_of_lt hj_lt] at hv; exact hv
    have hadj_close : J.Adj (P[p - 1]'(by omega)) (P[i.1 - 1]'(by omega)) := by
      simpa [show j.1 = i.1 - 1 by omega] using (Finset.mem_filter.mp hjB0).2.2
    let C := (P.take i.1).reverse ++ P.drop i.1
    have hC_perm : List.Perm C P :=
      ((List.reverse_perm _).append_right _).trans (by rw [List.take_append_drop])
    have htake_ne : P.take i.1 ≠ [] := by
      intro h; have h1 := congrArg List.length h
      rw [List.length_take_of_le (by omega), List.length_nil] at h1; omega
    have hdrop_ne : P.drop i.1 ≠ [] := by
      intro h; have h1 := congrArg List.length h
      rw [List.length_drop, hP_len, List.length_nil] at h1; omega
    have hrev_ne : (P.take i.1).reverse ≠ [] := List.reverse_ne_nil_iff.mpr htake_ne
    have hC_ch : C.IsChain J.Adj := by
      refine (List.isChain_reverse.mpr ((hP.2.2.take i.1).imp fun _ _ h => h.symm)).append
        (hP.2.2.drop i.1) ?_
      intro x hx y hy
      rw [List.getLast?_eq_some_getLast hrev_ne, Option.mem_some_iff] at hx
      rw [List.head?_eq_some_head hdrop_ne, Option.mem_some_iff] at hy
      have hgl : (P.take i.1).reverse.getLast hrev_ne = P[0]'(by omega) := by
        rw [List.getLast_reverse hrev_ne, List.head_eq_getElem_zero htake_ne, List.getElem_take]
      have hhd : (P.drop i.1).head hdrop_ne = P[i.1]'(by omega) := by
        simp only [List.head_eq_getElem_zero hdrop_ne, List.getElem_drop, Nat.add_zero]
      rw [← hx, ← hy, hgl, hhd]; exact hadj_join
    refine ⟨C, hC_perm, hC_ch, fun _ => ?_⟩
    rw [List.getLast_append_of_right_ne_nil _ _ hdrop_ne, List.head_append_of_ne_nil hrev_ne]
    have hlen_t : (P.take i.1).length = i.1 := List.length_take_of_le (by omega)
    have hgl : (P.drop i.1).getLast hdrop_ne = P[p - 1]'(by omega) := by
      rw [List.getLast_drop hdrop_ne, List.getLast_eq_getElem hneP]; simp [hP_len]
    have hhd : (P.take i.1).reverse.head hrev_ne = P[i.1 - 1]'(by omega) := by
      simp only [List.head_reverse hrev_ne, List.getLast_eq_getElem htake_ne, List.getElem_take, hlen_t]
    rw [hgl, hhd]; exact hadj_close

/-- **Lemma 9.2 (Elementary `P_ℓ`-Free Edge Bound):** For `ℓ ≥ 2`, any finite simple graph `J`
on `n` vertices containing no `ℓ`-vertex simple path satisfies `2|E(J)| ≤ (ℓ - 2) n`. -/
theorem two_mul_card_edges_le_of_no_path {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∀ (n : ℕ) {W : Type*} [Fintype W] [DecidableEq W] (J : SimpleGraph W) [DecidableRel J.Adj],
      Fintype.card W = n →
      (∀ P : List W, IsSimplePathList J P → P.length < ℓ) →
      2 * J.edgeFinset.card ≤ (ℓ - 2) * n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ J _ hn hnoP
    by_cases hn0 : n = 0
    · subst hn0
      have hEmpty : IsEmpty W := Fintype.card_eq_zero_iff.mp hn
      have h0 : J.edgeFinset = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e => by
        rcases e with ⟨a, _⟩; exact IsEmpty.elim hEmpty a
      simp [h0]
    by_cases hℓ2 : ℓ = 2
    · subst hℓ2
      have h0 : J.edgeFinset = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he => by
        rcases e with ⟨a, b⟩
        have hadj : J.Adj a b := (J.mem_edgeFinset).mp he
        have hP : IsSimplePathList J [a, b] :=
          ⟨by simp, List.nodup_cons.mpr ⟨by simp [J.ne_of_adj hadj], List.nodup_singleton b⟩,
            List.isChain_cons_cons.mpr ⟨hadj, .singleton _⟩⟩
        have hlt := hnoP [a, b] hP
        simp at hlt
      simp [h0]
    have hℓ3 : 3 ≤ ℓ := by omega
    have hn1 : 1 ≤ n := by omega
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W)
    let HasLen : ℕ → Prop := fun m => ∃ P : List W, IsSimplePathList J P ∧ P.length = m
    have hHas1 : HasLen 1 := ⟨[v₀], ⟨by simp, List.nodup_singleton v₀, .singleton _⟩, rfl⟩
    classical
    have hupper : ∀ m, HasLen m → m ≤ n := fun m ⟨P, hP, hm⟩ => by
      rw [← hm, ← hn, ← List.toFinset_card_of_nodup hP.2.1]
      exact Finset.card_le_univ P.toFinset
    let p := Nat.findGreatest HasLen n
    have hp_spec : HasLen p := Nat.findGreatest_spec (P := HasLen) (by omega) hHas1
    obtain ⟨P, hP, hP_len⟩ := hp_spec
    have hp1 : 1 ≤ p := by rw [← hP_len]; exact hP.1
    have hp_lt : p < ℓ := hP_len ▸ hnoP P hP
    have hmax : ∀ Q : List W, IsSimplePathList J Q → Q.length ≤ p := fun Q hQ =>
      Nat.le_findGreatest (hupper Q.length ⟨Q, hQ, rfl⟩) ⟨Q, hQ, rfl⟩
    have hsub_ind : ∀ {S : Set W} [DecidablePred (· ∈ S)] (J' : SimpleGraph S) [DecidableRel J'.Adj],
        (∀ x y : S, J'.Adj x y → J.Adj x.1 y.1) →
        ∀ Q : List S, IsSimplePathList J' Q → Q.length < ℓ := fun {S} _ J' _ hadj Q hQ => by
      have hQ' : IsSimplePathList J (Q.map Subtype.val) :=
        ⟨by simp [hQ.1], hQ.2.1.map Subtype.val_injective,
          by rw [List.isChain_map]; exact hQ.2.2.imp fun a b => hadj a b⟩
      simpa using hnoP (Q.map Subtype.val) hQ'
    have hc_erase : ∀ u : W, Fintype.card {x : W | x ≠ u} = n - 1 := fun u => by
      have heq : Fintype.card {x : W | x ≠ u} = (Finset.univ.erase u).card :=
        (Fintype.card_congr (Equiv.subtypeEquivRight fun x => by simp)).trans (Fintype.card_coe _)
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hn]
    have hdrop_u : ∀ u : W, 2 * J.degree u ≤ ℓ - 2 → 2 * J.edgeFinset.card ≤ (ℓ - 2) * n := fun u hdu => by
      have hsplit := two_mul_edges_erase_vertex J u
      let J' := J.induce {x : W | x ≠ u}
      have ih' := ih (n - 1) (by omega) J' (hc_erase u) (hsub_ind J' fun _ _ h => h)
      have h1 : (ℓ - 2) * (n - 1) + (ℓ - 2) = (ℓ - 2) * n := by
        rw [← Nat.mul_add_one, show n - 1 + 1 = n by omega]
      dsimp only [J'] at ih'; omega
    have hnbr0 : ∀ w ∈ J.neighborFinset (P[0]'(by omega)), w ∈ P := fun w hw => by
      by_contra hnP
      have hadj : J.Adj w (P[0]'(by omega)) := ((J.mem_neighborFinset _ _).mp hw).symm
      have hneP : P ≠ [] := List.ne_nil_of_length_pos hP.1
      have hQ : IsSimplePathList J (w :: P) :=
        ⟨by simp, List.nodup_cons.mpr ⟨hnP, hP.2.1⟩,
          List.IsChain.cons_of_ne_nil hneP hP.2.2 (by rw [List.head_eq_getElem_zero]; exact hadj)⟩
      have := hmax (w :: P) hQ; simp [hP_len] at this
    have hnbrE : ∀ w ∈ J.neighborFinset (P[p - 1]'(by omega)), w ∈ P := fun w hw => by
      by_contra hnP
      have hrev := isSimplePathList_reverse hP
      have hneP : P ≠ [] := List.ne_nil_of_length_pos hP.1
      have hrev_ne : P.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hneP
      have hadj : J.Adj w (P[p - 1]'(by omega)) := ((J.mem_neighborFinset _ _).mp hw).symm
      have hhd : P.reverse.head hrev_ne = P[p - 1]'(by omega) := by
        rw [List.head_reverse hrev_ne, List.getLast_eq_getElem hneP]; simp [hP_len]
      have hQ : IsSimplePathList J (w :: P.reverse) :=
        ⟨by simp, List.nodup_cons.mpr ⟨fun h => hnP (List.mem_reverse.mp h), hrev.2.1⟩,
          List.IsChain.cons_of_ne_nil hrev_ne hrev.2.2 (by rw [hhd]; exact hadj)⟩
      have := hmax (w :: P.reverse) hQ; simp [hP_len] at this
    by_cases hp1_eq : p = 1
    · exact hdrop_u (P[0]'(by omega)) (by
        have hnbr0' : ∀ w ∈ J.neighborFinset (P[0]'(by omega)), w ∈ P := hnbr0
        have hdeg0 : J.degree (P[0]'(by omega)) = 0 := by
          rw [← J.card_neighborFinset_eq_degree, Finset.card_eq_zero]
          refine Finset.eq_empty_iff_forall_notMem.mpr fun w hw => ?_
          obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp (hnbr0' w hw)
          have ht0 : t = 0 := by omega
          subst ht0; exact J.loopless.irrefl _ ((J.mem_neighborFinset _ _).mp hw)
        omega)
    · by_cases hdeg0_lo : 2 * J.degree (P[0]'(by omega)) ≤ ℓ - 2
      · exact hdrop_u (P[0]'(by omega)) hdeg0_lo
      · by_cases hdegE_lo : 2 * J.degree (P[p - 1]'(by omega)) ≤ ℓ - 2
        · exact hdrop_u (P[p - 1]'(by omega)) hdegE_lo
        · have hp2 : 2 ≤ p := by omega
          have hdeg0_hi : ℓ - 1 ≤ 2 * J.degree (P[0]'(by omega)) := by omega
          have hdegE_hi : ℓ - 1 ≤ 2 * J.degree (P[p - 1]'(by omega)) := by omega
          have hdeg_sum : p ≤ J.degree (P[0]'(by omega)) + J.degree (P[p - 1]'(by omega)) := by omega
          obtain ⟨C, hC_perm, hC_ch, hC_close⟩ :=
            longest_path_cycle_splice J hp2 P hP hP_len hnbr0 hnbrE hdeg_sum
          have hiso : ∀ x ∈ P.toFinset, ∀ y, J.Adj x y → y ∈ P.toFinset := fun x hx y hadj => by
            by_contra hyP
            have hxC : x ∈ C := hC_perm.mem_iff.mpr (List.mem_toFinset.mp hx)
            obtain ⟨t, ht, hx_eq⟩ := List.mem_iff_getElem.mp hxC
            let Crot := C.drop t ++ C.take t
            have hC_nd : C.Nodup := hC_perm.nodup_iff.mpr hP.2.1
            have hC_len : C.length = p := hC_perm.length_eq.trans hP_len
            have hC_ne : C ≠ [] := by intro h; simp [h] at hC_len; omega
            have hCrot_perm : List.Perm Crot C :=
              (List.perm_append_comm (l₁ := C.drop t) (l₂ := C.take t)).trans (by rw [List.take_append_drop])
            have hCrot_nd : Crot.Nodup := hCrot_perm.nodup_iff.mpr hC_nd
            have hCrot_len : Crot.length = p := hCrot_perm.length_eq.trans hC_len
            have hCrot_ne : Crot ≠ [] := by intro h; simp [h] at hCrot_len; omega
            have hCrot_head : Crot.head hCrot_ne = x := by
              have hd_ne : C.drop t ≠ [] := by
                intro h; have h1 := congrArg List.length h
                rw [List.length_drop, hC_len, List.length_nil] at h1; omega
              dsimp [Crot]; rw [List.head_append_of_ne_nil hd_ne, List.head_eq_getElem_zero hd_ne,
                List.getElem_drop]; simpa using hx_eq
            have hCrot_ch : Crot.IsChain J.Adj := by
              dsimp [Crot]
              by_cases ht0 : t = 0
              · subst ht0; simpa using hC_ch
              · refine (hC_ch.drop t).append (hC_ch.take t) ?_
                intro a ha b hb
                have hd_ne : C.drop t ≠ [] := by
                  intro h; have h1 := congrArg List.length h
                  rw [List.length_drop, hC_len, List.length_nil] at h1; omega
                have ht_ne : C.take t ≠ [] := by
                  intro h; have h1 := congrArg List.length h
                  rw [List.length_take_of_le (by omega), List.length_nil] at h1; omega
                rw [List.getLast?_eq_some_getLast hd_ne, Option.mem_some_iff] at ha
                rw [List.head?_eq_some_head ht_ne, Option.mem_some_iff] at hb
                rw [← ha, ← hb, List.getLast_drop hd_ne, List.head_take ht_ne]
                exact hC_close hC_ne
            have hyCrot : y ∉ Crot := fun h =>
              hyP (List.mem_toFinset.mpr (hC_perm.mem_iff.mp (hCrot_perm.mem_iff.mp h)))
            have hQ : IsSimplePathList J (y :: Crot) :=
              ⟨by simp, List.nodup_cons.mpr ⟨hyCrot, hCrot_nd⟩,
                List.IsChain.cons_of_ne_nil hCrot_ne hCrot_ch (by rw [hCrot_head]; exact hadj.symm)⟩
            have := hmax (y :: Crot) hQ; simp [hCrot_len] at this
          have hsplit := two_mul_edges_split_isolated J P.toFinset hiso
          let J1 := J.induce (P.toFinset : Set W)
          let J2 := J.induce {x : W | x ∉ P.toFinset}
          have hJ1_bd : 2 * J1.edgeFinset.card ≤ p * (p - 1) := by
            have hch := J1.card_edgeFinset_le_card_choose_two
            have hc1 : Fintype.card (P.toFinset : Set W) = p := by
              have heq := (Fintype.card_congr (Equiv.subtypeEquivRight
                (fun _ => Iff.rfl : ∀ x : W, x ∈ (P.toFinset : Set W) ↔ x ∈ P.toFinset))).trans
                (Fintype.card_coe P.toFinset)
              rw [heq, List.toFinset_card_of_nodup hP.2.1, hP_len]
            dsimp only [J1] at hch
            rw [hc1, Nat.choose_two_right] at hch
            have hdiv := Nat.div_mul_le_self (p * (p - 1)) 2
            dsimp only [J1]; omega
          have hJ1_bd2 : 2 * J1.edgeFinset.card ≤ (ℓ - 2) * p :=
            le_trans hJ1_bd (by rw [Nat.mul_comm (ℓ - 2) p]; exact Nat.mul_le_mul_left p (by omega))
          have hP_card : P.toFinset.card = p := by
            rw [List.toFinset_card_of_nodup hP.2.1, hP_len]
          have hc2 : Fintype.card {x : W | x ∉ P.toFinset} = n - p := by
            have heq : Fintype.card {x : W | x ∉ P.toFinset} = (Finset.univ \ P.toFinset).card :=
              (Fintype.card_congr (Equiv.subtypeEquivRight fun x => by simp)).trans
                (Fintype.card_coe _)
            have hcard_u : (Finset.univ \ P.toFinset).card + P.toFinset.card = n := by
              rw [← Finset.card_union_of_disjoint
                  (Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp hx).2),
                Finset.sdiff_union_of_subset (Finset.subset_univ _), Finset.card_univ, hn]
            omega
          have ih2 := ih (n - p) (by omega) J2 hc2 (hsub_ind J2 fun _ _ h => h)
          have hmul_sum : (ℓ - 2) * p + (ℓ - 2) * (n - p) = (ℓ - 2) * n := by
            rw [← Nat.mul_add, show p + (n - p) = n by
              have := Finset.card_le_univ P.toFinset; omega]
          dsimp only [J1, J2] at hJ1_bd2 ih2; omega

end
end KGLow
