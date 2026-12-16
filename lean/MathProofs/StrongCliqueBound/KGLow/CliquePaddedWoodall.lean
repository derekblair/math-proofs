import MathProofs.StrongCliqueBound.KGLow.CliquePaddedWoodall_Core
import MathProofs.StrongCliqueBound.KGLow.No3T_Accounting

/-!
  #10 `KGLow.CliquePaddedWoodall`: `padCliqueGraph_isC2kFree`, **Lemma 3.1**
  (`card_edges_le_hCPW_component`), and **Corollary 3.3** (`card_delGraph_edges_le_hCPW`,
  `PROOF_R1.md` §3).
-/

namespace KGLow

open SimpleGraph KGen

section

private lemma crossing_mem_v0 {W : Type*} (K : SimpleGraph W) {v₀ : W} (r : ℕ)
    {xa : W} (hxa : xa ≠ v₀) (ib : Fin r) :
    ∀ (mid : List (W ⊕ Fin r)),
      ((Sum.inl xa :: mid) ++ [Sum.inr ib]).IsChain (padCliqueGraph K v₀ r).Adj →
      Sum.inl v₀ ∈ mid
  | [], h => by
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at h
    exact absurd h.1 hxa
  | y :: mid', h => by
    simp only [List.cons_append, List.isChain_cons_cons] at h
    cases y with
    | inr j => exact absurd h.1 hxa
    | inl xy =>
      by_cases hyv : xy = v₀
      · subst hyv; simp
      · refine List.mem_cons_of_mem _ (crossing_mem_v0 K r hyv ib mid' ?_)
        simpa [List.cons_append] using h.2

private lemma padCliqueGraph_isC2kFree {W : Type*} [DecidableEq W]
    (K : SimpleGraph W) {k : ℕ} (hk : 3 ≤ k) (hK : KGen.IsC2kFree K k)
    (v₀ : W) {r : ℕ} (hr : r + 1 < 2 * k) :
    KGen.IsC2kFree (padCliqueGraph K v₀ r) k := by
  let Kp := padCliqueGraph K v₀ r
  rintro ⟨u₀, p, hp, hlen⟩
  let S := p.support
  have hS_len : S.length = 2 * k + 1 := by simp [S, p.length_support, hlen]
  have hS_ne : S ≠ [] := by intro h; simp [h] at hS_len
  let L := S.dropLast
  have hL_len : L.length = 2 * k := by simp [L, List.length_dropLast, hS_len]
  have hL_ne : L ≠ [] := by intro h; simp [h] at hL_len; omega
  have hS_eq : L ++ [u₀] = S := by
    have hgl : S.getLast hS_ne = u₀ := p.getLast_support
    simpa [L, hgl] using List.dropLast_append_getLast hS_ne
  have hS_ch : (L ++ [u₀]).IsChain Kp.Adj := hS_eq.symm ▸ p.isChain_adj_support
  have hL_ch : L.IsChain Kp.Adj := (List.isChain_append.mp hS_ch).1
  have hL_nd : L.Nodup := (p.tail_support_perm_dropLast_support.nodup_iff).mp hp.support_nodup
  have hL_head : L.head hL_ne = u₀ := by
    have hh := congrArg List.head? hS_eq
    rw [List.head?_append_of_ne_nil _ hL_ne, List.head?_eq_some_head hL_ne,
      List.head?_eq_some_head hS_ne, p.head_support, Option.some.injEq] at hh
    exact hh
  have hL_close : Kp.Adj (L.getLast hL_ne) (L.head hL_ne) := by
    rw [hL_head]
    exact (List.isChain_append.mp hS_ch).2.2 _ (List.getLast?_eq_some_getLast hL_ne) u₀ rfl
  by_cases hcase1 : ∀ z ∈ L, ∃ x : W, z = Sum.inl x
  · choose fn hfn using fun (z : {z : W ⊕ Fin r // z ∈ L}) => hcase1 z.1 z.2
    let LW : List W := L.attach.map fn
    have hLW_len : LW.length = 2 * k := by simp [LW, hL_len]
    have hLW_nd : LW.Nodup := by
      rw [List.nodup_map_iff_inj_on (List.nodup_attach.mpr hL_nd)]
      intro ⟨z₁, hz₁⟩ _ ⟨z₂, hz₂⟩ _ heq
      have h1 : z₁ = Sum.inl (fn ⟨z₁, hz₁⟩) := hfn ⟨z₁, hz₁⟩
      have h2 : z₂ = Sum.inl (fn ⟨z₂, hz₂⟩) := hfn ⟨z₂, hz₂⟩
      exact Subtype.ext (h1.trans ((congrArg Sum.inl heq).trans h2.symm))
    have hL_map : LW.map Sum.inl = L := by
      have h0 : LW.map Sum.inl = L.attach.map (fun x => id x.1) := by
        simp only [LW, List.map_map]
        exact List.map_congr_left fun x _ => (hfn x).symm
      rw [h0, List.attach_map_val (f := id), List.map_id]
    have hLW_ch : LW.IsChain K.Adj :=
      (List.isChain_map (R := Kp.Adj) (f := Sum.inl)).mp (hL_map ▸ hL_ch)
    have hLW_ne : LW ≠ [] := by intro h; simp [h] at hLW_len; omega
    have hLW_close : K.Adj (LW.getLast hLW_ne) (LW.head hLW_ne) := by
      have hmap_ne : LW.map (Sum.inl : W → W ⊕ Fin r) ≠ [] := hL_map.symm ▸ hL_ne
      have h1 : Sum.inl (LW.getLast hLW_ne) = L.getLast hL_ne := by
        simp only [← List.getLast_map (f := Sum.inl) hmap_ne, hL_map]
      have h2 : Sum.inl (LW.head hLW_ne) = L.head hL_ne := by
        simp only [← List.head_map (f := Sum.inl) hmap_ne, hL_map]
      exact (h1 ▸ h2 ▸ hL_close : Kp.Adj (Sum.inl _) (Sum.inl _))
    obtain ⟨w, q, hq, hqlen⟩ := CCKP43.list_to_isCycle LW (by omega) hLW_nd hLW_ch hLW_close
    exact hK ⟨w, q, hq, hqlen.trans hLW_len⟩
  · by_cases hcase2 : ∀ z ∈ L, z = Sum.inl v₀ ∨ ∃ i : Fin r, z = Sum.inr i
    · have hsub : L.toFinset ⊆ insert (Sum.inl v₀) (Finset.univ.image Sum.inr) := by
        intro z hz
        rcases hcase2 z (List.mem_toFinset.mp hz) with rfl | ⟨i, rfl⟩
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hL_nd, hL_len] at hcard
      have hcard2 := le_trans hcard (Finset.card_insert_le _ _)
      have himg : (Finset.univ.image (Sum.inr : Fin r → W ⊕ Fin r)).card ≤ r :=
        Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
      omega
    · simp only [not_forall, not_exists] at hcase1 hcase2
      obtain ⟨b, hbL, hb_not_inl⟩ := hcase1
      obtain ⟨ib, rfl⟩ : ∃ ib : Fin r, b = Sum.inr ib := by
        cases b with
        | inl x => exact absurd rfl (hb_not_inl x)
        | inr i => exact ⟨i, rfl⟩
      obtain ⟨a, haL, ha_not⟩ := hcase2
      obtain ⟨xa, hxa_ne, rfl⟩ : ∃ xa : W, xa ≠ v₀ ∧ a = Sum.inl xa := by
        cases a with
        | inl x => exact ⟨x, fun h => ha_not (Or.inl (congrArg Sum.inl h)), rfl⟩
        | inr i => exact absurd (Or.inr ⟨i, rfl⟩) ha_not
      obtain ⟨ia, hia, ha_eq⟩ := List.mem_iff_getElem.mp haL
      let L' := L.drop ia ++ L.take ia
      have hL'_perm : List.Perm L' L :=
        (List.perm_append_comm (l₁ := L.drop ia) (l₂ := L.take ia)).trans
          (by rw [List.take_append_drop])
      have hL'_nd : L'.Nodup := hL'_perm.nodup_iff.mpr hL_nd
      have hL'_len : L'.length = 2 * k := by rw [hL'_perm.length_eq, hL_len]
      have hL'_ne : L' ≠ [] := by intro h; simp [h] at hL'_len; omega
      have hL'_head : L'[0]'(by omega) = Sum.inl xa := by
        have hlen_d : 0 < (L.drop ia).length := by rw [List.length_drop, hL_len]; omega
        dsimp [L']; rw [List.getElem_append_left hlen_d, List.getElem_drop]; simpa using ha_eq
      have hL'_ch : L'.IsChain Kp.Adj := by
        dsimp [L']
        by_cases hia0 : ia = 0
        · subst hia0; simpa using hL_ch
        · refine (hL_ch.drop ia).append (hL_ch.take ia) ?_
          intro x hx y hy
          have hne_d : L.drop ia ≠ [] := by
            intro h; have h1 := congrArg List.length h
            rw [List.length_drop, hL_len, List.length_nil] at h1; omega
          have hne_t : L.take ia ≠ [] := by
            intro h; have h1 := congrArg List.length h
            rw [List.length_take_of_le (by omega), List.length_nil] at h1; omega
          rw [List.getLast?_eq_some_getLast hne_d, Option.mem_some_iff] at hx
          rw [List.head?_eq_some_head hne_t, Option.mem_some_iff] at hy
          rw [← hx, ← hy, List.getLast_drop hne_d, List.head_take hne_t]
          exact hL_close
      have hL'_close : Kp.Adj (L'.getLast hL'_ne) (L'[0]'(by omega)) := by
        rw [← List.head_eq_getElem_zero hL'_ne]
        dsimp [L']
        by_cases hia0 : ia = 0
        · subst hia0; simpa using hL_close
        · have hne_t : L.take ia ≠ [] := by
            intro h; have h1 := congrArg List.length h
            rw [List.length_take_of_le (by omega), List.length_nil] at h1; omega
          have hne_d : L.drop ia ≠ [] := by
            intro h; have h1 := congrArg List.length h
            rw [List.length_drop, hL_len, List.length_nil] at h1; omega
          rw [List.getLast_append_of_right_ne_nil _ _ hne_t, List.head_append_of_ne_nil hne_d]
          have hlen_t : (L.take ia).length = ia := List.length_take_of_le (by omega)
          have h1 : (L.take ia).getLast hne_t = L[ia - 1]'(by omega) := by
            simp only [List.getLast_eq_getElem hne_t, List.getElem_take, hlen_t]
          have h2 : (L.drop ia).head hne_d = L[ia]'hia := by
            simp only [List.head_eq_getElem_zero hne_d, List.getElem_drop, Nat.add_zero]
          rw [h1, h2]
          have hc := (List.isChain_iff_getElem.mp hL_ch) (ia - 1) (by omega)
          have hidx : ia - 1 + 1 = ia := by omega
          simpa only [hidx] using hc
      obtain ⟨ib_idx, hib_idx, hb_eq⟩ := List.mem_iff_getElem.mp (hL'_perm.mem_iff.mpr hbL)
      have hib_pos : 0 < ib_idx := Nat.pos_of_ne_zero fun h0 => by
        subst h0; rw [hL'_head] at hb_eq; cases hb_eq
      let P1_mid := (L'.take ib_idx).tail
      have hP1_eq : L'.take (ib_idx + 1) = Sum.inl xa :: P1_mid ++ [Sum.inr ib] := by
        have ht_ne : L'.take ib_idx ≠ [] := by
          intro h; have h1 := congrArg List.length h
          rw [List.length_take_of_le (by omega), List.length_nil] at h1; omega
        have hhd : (L'.take ib_idx).head ht_ne = Sum.inl xa := by
          rw [List.head_eq_getElem_zero ht_ne, List.getElem_take]; exact hL'_head
        have h1 : L'.take ib_idx = Sum.inl xa :: P1_mid := by
          conv_lhs => rw [← List.cons_head_tail ht_ne, hhd]
        rw [List.take_succ_eq_append_getElem hib_idx, hb_eq, h1]
      have hP1_ch : ((Sum.inl xa :: P1_mid) ++ [Sum.inr ib]).IsChain Kp.Adj :=
        hP1_eq ▸ hL'_ch.take (ib_idx + 1)
      have hv0_P1 : Sum.inl v₀ ∈ P1_mid := crossing_mem_v0 K r hxa_ne ib P1_mid hP1_ch
      let P2 := L'.drop ib_idx ++ [Sum.inl xa]
      have hP2_ch : P2.IsChain Kp.Adj := by
        refine (hL'_ch.drop ib_idx).append (List.isChain_singleton _) ?_
        intro x hx y hy
        have hne_d : L'.drop ib_idx ≠ [] := by
          intro h; have h1 := congrArg List.length h
          rw [List.length_drop, hL'_len, List.length_nil] at h1; omega
        rw [List.getLast?_eq_some_getLast hne_d, Option.mem_some_iff] at hx
        simp only [List.head?_cons, Option.mem_some_iff] at hy
        rw [← hx, ← hy, List.getLast_drop hne_d, ← hL'_head]; exact hL'_close
      have hP2_rev_ch : P2.reverse.IsChain Kp.Adj := by
        rw [List.isChain_reverse]
        exact hP2_ch.imp (fun _ _ h => h.symm)
      have hL_drop_eq : L'.drop ib_idx = Sum.inr ib :: L'.drop (ib_idx + 1) := by
        rw [← hb_eq]; exact (List.getElem_cons_drop hib_idx).symm
      have hP2_rev_eq : P2.reverse = Sum.inl xa :: (L'.drop (ib_idx + 1)).reverse ++ [Sum.inr ib] := by
        dsimp [P2]; rw [hL_drop_eq]; simp [List.reverse_cons, List.cons_append]
      have hv0_P2 : Sum.inl v₀ ∈ L'.drop (ib_idx + 1) :=
        List.mem_reverse.mp (crossing_mem_v0 K r hxa_ne ib _ (hP2_rev_eq ▸ hP2_rev_ch))
      have hL'_split : L' = L'.take ib_idx ++ L'.drop ib_idx := (List.take_append_drop ib_idx L').symm
      rw [hL_drop_eq] at hL'_split
      have hnd_split : (L'.take ib_idx ++ Sum.inr ib :: L'.drop (ib_idx + 1)).Nodup := hL'_split ▸ hL'_nd
      exact (List.nodup_append.mp hnd_split).2.2 (Sum.inl v₀) (List.mem_of_mem_tail hv0_P1)
        (Sum.inl v₀) (List.mem_cons_of_mem (Sum.inr ib) hv0_P2) rfl

/-- **Lemma 3.1 (Single-Component CPW Bound):** under `WoodallThm4Prop k`, any `C_{2k}`-free
graph `K` with `t = |V(K)| / 2 ≤ 2k - 1` has `|E(K)| ≤ hCPW k t`. -/
theorem card_edges_le_hCPW_component {k : ℕ} (hk : 3 ≤ k) (hW : WoodallThm4Prop k)
    {W : Type*} [Fintype W] [DecidableEq W] (K : SimpleGraph W) [DecidableRel K.Adj]
    (hK : KGen.IsC2kFree K k) (ht : Fintype.card W / 2 ≤ 2 * k - 1) :
    K.edgeFinset.card ≤ hCPW k (Fintype.card W / 2) := by
  by_cases h1 : Fintype.card W / 2 ≤ k - 1
  · unfold hCPW; rw [ite_eq_left h1]
    have hbd := K.card_edgeFinset_le_card_choose_two
    have hn : Fintype.card W ≤ 2 * (Fintype.card W / 2) + 1 := by omega
    have hmul : Fintype.card W * (Fintype.card W - 1) ≤
        (2 * (Fintype.card W / 2) + 1) * (2 * (Fintype.card W / 2)) := Nat.mul_le_mul hn (by omega)
    have hdiv := Nat.div_le_div_right (c := 2) hmul
    rw [← Nat.choose_two_right] at hdiv
    have h2 : (2 * (Fintype.card W / 2) + 1) * (2 * (Fintype.card W / 2)) / 2 =
        (Fintype.card W / 2) * (2 * (Fintype.card W / 2) + 1) := by
      rw [Nat.mul_comm (2 * _ + 1) _, Nat.mul_assoc 2 _ _]; omega
    exact le_trans hbd (h2 ▸ hdiv)
  · by_cases h2 : Fintype.card W / 2 ≤ 2 * k - 2
    · unfold hCPW; rw [ite_eq_right h1, ite_eq_left h2]
      have hn_lo : 2 * k ≤ Fintype.card W := by omega
      have hn_hi : Fintype.card W ≤ 4 * k - 3 := by omega
      have hneW : Nonempty W := Fintype.card_pos_iff.mp (by omega)
      let v₀ : W := Classical.arbitrary W
      let r := 4 * k - 3 - Fintype.card W
      have hr : r + 1 < 2 * k := by omega
      let Kp := padCliqueGraph K v₀ r
      classical
      have hKp_free : KGen.IsC2kFree Kp k := padCliqueGraph_isC2kFree K hk hK v₀ hr
      have hKp_card : Fintype.card (W ⊕ Fin r) = 4 * k - 3 := by
        rw [Fintype.card_sum, Fintype.card_fin]; omega
      have hWd := woodall_c2kfree_of_prop hW Kp (by omega) hKp_free
      rw [hKp_card, padCliqueGraph_card_edges] at hWd
      have h6le : 6 * k ≤ 4 * k * k := Nat.mul_le_mul_right k (by omega : 6 ≤ 4 * k)
      have h4kk : ((4 * k * k : ℕ) : ℤ) = 4 * ((k : ℤ) * k) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Int.mul_assoc]
      have hsq : (4 * k - 3) * (4 * k - 3) / 4 = 4 * k * k - 6 * k + 2 := by
        have h4 : (4 * k - 3) * (4 * k - 3) = 4 * (4 * k * k - 6 * k + 2) + 1 := by
          rw [← Int.ofNat_inj]
          have hsub : ((4 * k - 3 : ℕ) : ℤ) = 4 * k - 3 := by omega
          have hsub2 : ((4 * k * k - 6 * k + 2 : ℕ) : ℤ) = 4 * ((k : ℤ) * k) - 6 * k + 2 := by
            rw [Nat.cast_add, Nat.cast_sub h6le, h4kk, Nat.cast_mul]
            simp only [Nat.cast_ofNat]
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hsub, hsub2, Nat.cast_ofNat, Nat.cast_one]
          grind
        rw [h4]; omega
      have hs_ge : (2 * k - 2 - Fintype.card W / 2) * (2 * (2 * k - 2 - Fintype.card W / 2) + 1) ≤
          (r + 1) * r / 2 := by
        have ha : 2 * (2 * k - 2 - Fintype.card W / 2) + 1 ≤ r + 1 := by omega
        have hb : 2 * (2 * k - 2 - Fintype.card W / 2) ≤ r := by omega
        have hmul := Nat.mul_le_mul ha hb
        have hdiv := Nat.div_le_div_right (c := 2) hmul
        have h2s : (2 * (2 * k - 2 - Fintype.card W / 2) + 1) * (2 * (2 * k - 2 - Fintype.card W / 2)) / 2 =
            (2 * k - 2 - Fintype.card W / 2) * (2 * (2 * k - 2 - Fintype.card W / 2) + 1) := by
          rw [Nat.mul_comm (2 * _ + 1) _, Nat.mul_assoc 2 _ _]; omega
        exact h2s ▸ hdiv
      rw [hsq] at hWd; omega
    · unfold hCPW; rw [ite_eq_right h1, ite_eq_right h2]
      have hn_lo : 4 * k - 3 ≤ Fintype.card W := by omega
      have hn_hi : Fintype.card W ≤ 4 * k - 1 := by omega
      have hWd := woodall_c2kfree_of_prop hW K hn_lo hK
      have hdiv := Nat.div_le_div_right (c := 4) (Nat.mul_le_mul hn_hi hn_hi)
      have h2le : 2 * k ≤ 4 * k * k := Nat.mul_le_mul_right k (by omega : 2 ≤ 4 * k)
      have h4kk : ((4 * k * k : ℕ) : ℤ) = 4 * ((k : ℤ) * k) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Int.mul_assoc]
      have h4 : (4 * k - 1) * (4 * k - 1) / 4 = 4 * k * k - 2 * k := by
        have h4eq : (4 * k - 1) * (4 * k - 1) = 4 * (4 * k * k - 2 * k) + 1 := by
          rw [← Int.ofNat_inj]
          have hsub : ((4 * k - 1 : ℕ) : ℤ) = 4 * k - 1 := by omega
          have hsub2 : ((4 * k * k - 2 * k : ℕ) : ℤ) = 4 * ((k : ℤ) * k) - 2 * k := by
            rw [Nat.cast_sub h2le, h4kk, Nat.cast_mul, Nat.cast_ofNat]
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hsub, hsub2, Nat.cast_ofNat, Nat.cast_one]
          grind
        rw [h4eq]; omega
      exact le_trans hWd (le_trans hdiv (by rw [h4]))

section ClassicalBridge

open scoped Classical

/-- **Corollary 3.3 (Exterior Edge Bound on `H - U`):** Under `WoodallThm4Prop k`,
`(delGraph (edgeInducedGraph G C hC) U).edgeFinset.card ≤ hCPW k (compHalfSum _ U)`. -/
theorem card_delGraph_edges_le_hCPW {V : Type*} [Fintype V]
    (G : SimpleGraph V) {k : ℕ} (hk : 3 ≤ k) (hC2k : KGen.IsC2kFree G k)
    (hW : WoodallThm4Prop k) (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
    (U : Finset V)
    (hT : KGen.compHalfSum (KGen.edgeInducedGraph G C hC) U ≤ 2 * k - 1) :
    (KGen.delGraph (KGen.edgeInducedGraph G C hC) U).edgeFinset.card ≤
      hCPW k (KGen.compHalfSum (KGen.edgeInducedGraph G C hC) U) := by
  let H := KGen.edgeInducedGraph G C hC
  have hH_free : KGen.IsC2kFree H k := KGen.isC2kFree_of_le (KGen.edgeInducedGraph_le G C hC) hC2k
  let embDel : KGen.delGraph H U ↪g H :=
    { toFun := Subtype.val
      inj' := Subtype.val_injective
      map_rel_iff' := by
        intro ⟨x, hx⟩ ⟨y, hy⟩
        change H.Adj x y ↔ (KGen.delGraph H U).Adj ⟨x, hx⟩ ⟨y, hy⟩
        simp only [KGen.delGraph, SimpleGraph.Subgraph.coe_adj,
          SimpleGraph.Subgraph.deleteVerts_adj, SimpleGraph.Subgraph.top_adj,
          SimpleGraph.Subgraph.verts_top, Set.mem_univ, true_and]
        exact ⟨fun h => ⟨hx.2, hy.2, h⟩, fun ⟨_, _, h⟩ => h⟩ }
  have hDel_free : KGen.IsC2kFree (KGen.delGraph H U) k := KGen.isC2kFree_of_embedding embDel hH_free
  rw [KGen.card_edgeFinset_delGraph_eq_sum_components]
  have hcomp_bound : ∀ c : (KGen.delGraph H U).ConnectedComponent,
      ((KGen.delGraph H U).induce c.supp).edgeFinset.card ≤ hCPW k (c.supp.ncard / 2) := by
    intro c
    have hc_free : KGen.IsC2kFree ((KGen.delGraph H U).induce c.supp) k :=
      KGen.isC2kFree_of_embedding (SimpleGraph.Embedding.induce c.supp) hDel_free
    let cf := Finset.univ.filter fun v => (KGen.delGraph H U).connectedComponentMk v = c
    have hcf_coe : (cf : Set ((⊤ : H.Subgraph).deleteVerts (U : Set V)).verts) = c.supp := by
      ext v; simp [cf, ConnectedComponent.mem_supp_iff]
    have hcard_cf : Fintype.card c.supp = cf.card := by
      rw [← Fintype.card_coe cf]
      exact Fintype.card_congr
        { toFun := fun v => ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩⟩
          invFun := fun v => ⟨v.1, (Finset.mem_filter.mp v.2).2⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => Subtype.ext rfl }
    have hcf_ncard : cf.card = c.supp.ncard := by
      rw [← hcf_coe, Set.ncard_coe_finset]
    have hc_card : Fintype.card c.supp = c.supp.ncard := hcard_cf.trans hcf_ncard
    have htc : c.supp.ncard / 2 ≤ 2 * k - 1 := by
      have hs := Finset.single_le_sum (f := fun c' : (KGen.delGraph H U).ConnectedComponent => c'.supp.ncard / 2)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
      exact le_trans hs hT
    have h0 := card_edges_le_hCPW_component hk hW ((KGen.delGraph H U).induce c.supp) hc_free
      (hc_card ▸ htc)
    rwa [hc_card] at h0
  have hsum_hcpw : ∀ s : Finset (KGen.delGraph H U).ConnectedComponent,
      ∑ c ∈ s, c.supp.ncard / 2 ≤ 2 * k - 1 →
      ∑ c ∈ s, hCPW k (c.supp.ncard / 2) ≤ hCPW k (∑ c ∈ s, c.supp.ncard / 2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp [hCPW]
    | @insert a s ha ih =>
      intro hs
      rw [Finset.sum_insert ha] at hs ⊢
      rw [Finset.sum_insert ha]
      exact le_trans (Nat.add_le_add_left (ih (by omega)) _) (hCPW_superadd hk hs)
  calc ∑ c : (KGen.delGraph H U).ConnectedComponent, ((KGen.delGraph H U).induce c.supp).edgeFinset.card
      ≤ ∑ c : (KGen.delGraph H U).ConnectedComponent, hCPW k (c.supp.ncard / 2) :=
        Finset.sum_le_sum fun c _ => hcomp_bound c
    _ ≤ hCPW k (∑ c : (KGen.delGraph H U).ConnectedComponent, c.supp.ncard / 2) := hsum_hcpw _ hT

end ClassicalBridge

end
end KGLow
