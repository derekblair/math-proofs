module

public import KGLow.K4_PathFree

/-!
  #13 `KGLow.K4_P7Free`: **Corollary 9.3(1)** — Every `C_8`-free finite simple graph `K`
  on `≤ 15` vertices satisfies `|E(K)| ≤ 75`, pure Mathlib (`PROOF_R1.md` §9.2).
-/

namespace KGLow

open SimpleGraph

@[expose] public section

private lemma mem_support_of_mem_edges {W : Type*} {K : SimpleGraph W} :
    ∀ {a b : W} (w : K.Walk a b) {x y : W}, s(x, y) ∈ w.edges → x ∈ w.support ∧ y ∈ w.support
  | _, _, Walk.nil, _, _, h => by simp at h
  | a, _, Walk.cons (v := b) h w, x, y, hmem => by
    simp only [Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with heq | htail
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Walk.start_mem_support _, Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ (Walk.start_mem_support _)⟩
      · exact ⟨Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ (Walk.start_mem_support _), Walk.start_mem_support _⟩
    · have ih := mem_support_of_mem_edges w htail
      exact ⟨Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ ih.1,
        Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ ih.2⟩

private def pathToWalk {W : Type*} {K : SimpleGraph W} :
    ∀ (Q : List W) (hQ : Q ≠ []), Q.IsChain K.Adj →
      { q : K.Walk (Q.head hQ) (Q.getLast hQ) // q.support = Q ∧ q.length + 1 = Q.length }
  | [], hQ, _ => absurd rfl hQ
  | [_], _, _ => ⟨Walk.nil, rfl, rfl⟩
  | x :: y :: t, _, hch => by
    have hne : y :: t ≠ [] := List.cons_ne_nil y t
    obtain ⟨q, hsup, hlen⟩ := pathToWalk (y :: t) hne (List.isChain_cons_cons.mp hch).2
    have hadj : K.Adj x ((y :: t).head hne) := (List.isChain_cons_cons.mp hch).1
    exact ⟨Walk.cons hadj q,
      by change x :: q.support = x :: y :: t; rw [hsup],
      by change (q.length + 1) + 1 = (y :: t).length + 1; omega⟩

/-- **Corollary 9.3(1):** Every `C_8`-free finite simple graph `K` on `≤ 15` vertices has `|E(K)| ≤ 75`. -/
theorem c8free_n_le_15_edges_le_75 {W : Type*} [Fintype W] [DecidableEq W]
    (K : SimpleGraph W) [DecidableRel K.Adj]
    (hn : Fintype.card W ≤ 15)
    (hC8 : ¬ ∃ (u : W) (p : K.Walk u u), p.IsCycle ∧ p.length = 8) :
    K.edgeFinset.card ≤ 75 := by
  by_cases hdeg10 : ∀ v : W, K.degree v ≤ 10
  · have hsum := K.sum_degrees_eq_twice_card_edges
    have hle : ∑ v : W, K.degree v ≤ Fintype.card W * 10 := by
      calc ∑ v : W, K.degree v ≤ ∑ _v : W, 10 := Finset.sum_le_sum fun v _ => hdeg10 v
        _ = Fintype.card W * 10 := by simp
    omega
  · simp only [not_forall, not_le] at hdeg10
    obtain ⟨v, hv⟩ := hdeg10
    let N := K.neighborFinset v
    let R := Finset.univ.erase v \ N
    have hvN : v ∉ N := K.notMem_neighborFinset_self v
    have hNR_disj : Disjoint N R := disjoint_sdiff_self_right
    have hvR : v ∉ R := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
    have hpart : insert v (N ∪ R) = Finset.univ := by
      ext x
      simp only [N, R, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase,
        Finset.mem_univ, and_true, iff_true]
      by_cases hxv : x = v
      · left; exact hxv
      · right; by_cases hxN : x ∈ K.neighborFinset v
        · left; exact hxN
        · right; exact ⟨hxv, hxN⟩
    have hcard_NR : N.card + R.card + 1 = Fintype.card W := by
      have h0 := congrArg Finset.card hpart
      rw [Finset.card_insert_of_notMem (fun h => by rcases Finset.mem_union.mp h with h | h <;> [exact hvN h; exact hvR h]),
        Finset.card_union_of_disjoint hNR_disj, Finset.card_univ] at h0
      omega
    let JN := K.induce (N : Set W)
    have hP7_free : ∀ Q : List N, IsSimplePathList JN Q → Q.length < 7 := fun Q hQ => by
      by_contra hlen7
      let Q' := (Q.take 7).map Subtype.val
      have hQ' : IsSimplePathList K Q' :=
        ⟨by simp [Q', List.length_take]; omega,
         List.Nodup.map Subtype.val_injective hQ.2.1.take,
         by rw [List.isChain_map]; exact (hQ.2.2.take 7).imp fun _ _ h => h⟩
      have hQ'_len : Q'.length = 7 := by simp [Q', List.length_take]; omega
      have hQ'_ne : Q' ≠ [] := by intro h; simp [h] at hQ'_len
      have hv_not : v ∉ Q' := fun h => by
        obtain ⟨y, _, hy⟩ := List.mem_map.mp h; exact hvN (hy ▸ y.2)
      obtain ⟨q, hq_sup, hq_len⟩ := pathToWalk Q' hQ'_ne hQ'.2.2
      have hmem_Q : ∀ w ∈ Q', w ∈ N := fun w hw => by
        obtain ⟨y, _, hy⟩ := List.mem_map.mp hw; exact hy ▸ y.2
      have hhead : K.Adj v (Q'.head hQ'_ne) :=
        (K.mem_neighborFinset v _).mp (hmem_Q _ (List.head_mem hQ'_ne))
      have hlast : K.Adj (Q'.getLast hQ'_ne) v :=
        ((K.mem_neighborFinset v _).mp (hmem_Q _ (List.getLast_mem hQ'_ne))).symm
      let q' : K.Walk v (Q'.getLast hQ'_ne) := Walk.cons hhead q
      let cyc : K.Walk v v := q'.concat hlast
      have hcyc_len : cyc.length = 8 := by dsimp [cyc, q']; rw [Walk.length_concat]; omega
      have hq'_sup : q'.support = v :: Q' := by dsimp [q']; rw [hq_sup]
      have hq'_path : q'.IsPath := Walk.IsPath.mk' (by rw [hq'_sup]; exact List.nodup_cons.mpr ⟨hv_not, hQ'.2.1⟩)
      have hnot_edge : s(Q'.getLast hQ'_ne, v) ∉ q'.edges := fun he => by
        dsimp [q'] at he; rw [List.mem_cons] at he
        rcases he with heq | he_q
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨hgl_v, _⟩ | ⟨hgl_hd, _⟩
          · exact hv_not (hgl_v ▸ List.getLast_mem hQ'_ne)
          · rw [List.getLast_eq_getElem hQ'_ne, List.head_eq_getElem_zero hQ'_ne] at hgl_hd
            have hidx := (List.Nodup.getElem_inj_iff hQ'.2.1).mp hgl_hd
            omega
        · exact hv_not (hq_sup ▸ (mem_support_of_mem_edges q he_q).2)
      have hcyc_edges : cyc.edges.Nodup := by
        dsimp [cyc]; rw [Walk.edges_concat, List.concat_eq_append, List.nodup_append]
        exact ⟨hq'_path.edges_nodup, List.nodup_singleton _, fun e he b hb heq => by
          rw [List.mem_singleton.mp hb] at heq; exact hnot_edge (heq ▸ he)⟩
      have hcyc_sup_tail : cyc.support.tail = Q' ++ [v] := by
        dsimp [cyc, q']; rw [Walk.support_concat, hq_sup]
      have hcyc_tail_nd : cyc.support.tail.Nodup := by
        rw [hcyc_sup_tail, List.nodup_append]
        refine ⟨hQ'.2.1, List.nodup_singleton v, fun a ha b hb heq => ?_⟩
        rw [List.mem_singleton.mp hb] at heq; exact hv_not (heq ▸ ha)
      have hcyc_ne : cyc ≠ Walk.nil := fun h => by have := congrArg Walk.length h; simp [hcyc_len] at this
      exact hC8 ⟨v, cyc, ⟨⟨⟨hcyc_edges⟩, hcyc_ne⟩, hcyc_tail_nd⟩, hcyc_len⟩
    have hJN := two_mul_card_edges_le_of_no_path (by decide : 2 ≤ 7) N.card JN (Fintype.card_coe N) hP7_free
    have hpart_edge := Finset.card_filter_add_card_filter_not (s := K.edgeFinset) (p := fun e => v ∈ e)
    have hv_edges : (K.edgeFinset.filter fun e => v ∈ e).card = N.card := by
      rw [card_filter_mem_edgeFinset_eq_degree, K.card_neighborFinset_eq_degree]
    let E_no_v := K.edgeFinset.filter (fun e => v ∉ e)
    let E_NN := E_no_v.filter (fun e => ∀ w ∈ e, w ∈ N)
    let E_rem := E_no_v.filter (fun e => ¬ ∀ w ∈ e, w ∈ N)
    have hpart2 : E_NN.card + E_rem.card = E_no_v.card :=
      Finset.card_filter_add_card_filter_not (s := E_no_v) (p := fun e => ∀ w ∈ e, w ∈ N)
    let E_NR := E_rem.filter (fun e => ∃ w ∈ e, w ∈ N)
    let E_RR := E_rem.filter (fun e => ¬ ∃ w ∈ e, w ∈ N)
    have hpart3 : E_NR.card + E_RR.card = E_rem.card :=
      Finset.card_filter_add_card_filter_not (s := E_rem) (p := fun e => ∃ w ∈ e, w ∈ N)
    have hENN_eq : E_NN.card = JN.edgeFinset.card := by
      symm
      refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
      · intro e he
        rcases e with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        have hadj : K.Adj a b := (JN.mem_edgeFinset).mp he
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(K.mem_edgeFinset).mpr hadj, fun hv_e => ?_⟩, ?_⟩
        · rcases Sym2.mem_iff.mp hv_e with rfl | rfl <;> contradiction
        · intro w hw; rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
      · intro _ _ _ _ heq; exact Sym2.map.injective Subtype.val_injective heq
      · intro e he
        obtain ⟨heNo, hall⟩ := Finset.mem_filter.mp he
        obtain ⟨heK, _⟩ := Finset.mem_filter.mp heNo
        rcases e with ⟨a, b⟩
        exact ⟨s(⟨a, hall a (Sym2.mem_mk_left a b)⟩, ⟨b, hall b (Sym2.mem_mk_right a b)⟩),
          (JN.mem_edgeFinset).mpr ((K.mem_edgeFinset).mp heK), rfl⟩
    have hNR_bd : E_NR.card ≤ N.card * R.card := by
      have hsub : E_NR ⊆ (N ×ˢ R).image (fun p => s(p.1, p.2)) := by
        intro e he
        obtain ⟨heRem, ⟨a, hae, haN⟩⟩ := Finset.mem_filter.mp he
        obtain ⟨heNo, hnotN⟩ := Finset.mem_filter.mp heRem
        obtain ⟨_, hv_e⟩ := Finset.mem_filter.mp heNo
        simp only [not_forall] at hnotN
        obtain ⟨b, hbe, hbN⟩ := hnotN
        have hba : b ≠ a := fun h => hbN (h ▸ haN)
        have hbv : b ≠ v := fun h => hv_e (h ▸ hbe)
        have hbR : b ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hbv, Finset.mem_univ _⟩, hbN⟩
        have heq : e = s(a, b) := by
          rcases e with ⟨x, y⟩
          rcases Sym2.mem_iff.mp hae with rfl | rfl <;> rcases Sym2.mem_iff.mp hbe with rfl | rfl
          · exact absurd rfl hba
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hba
        exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨haN, hbR⟩, heq.symm⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_product]))
    have hRR_bd : E_RR.card ≤ R.card.choose 2 := by
      have hsub : E_RR ⊆ (K.induce (R : Set W)).edgeFinset.image (Sym2.map Subtype.val) := by
        intro e he
        obtain ⟨heRem, hnoN⟩ := Finset.mem_filter.mp he
        obtain ⟨heNo, _⟩ := Finset.mem_filter.mp heRem
        obtain ⟨heK, hv_e⟩ := Finset.mem_filter.mp heNo
        have hallR : ∀ w ∈ e, w ∈ R := fun w hw => by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
          · intro rfl; exact hv_e hw
          · intro hwN; exact hnoN ⟨w, hw, hwN⟩
        rcases e with ⟨a, b⟩
        exact Finset.mem_image.mpr ⟨s(⟨a, hallR a (Sym2.mem_mk_left a b)⟩,
          ⟨b, hallR b (Sym2.mem_mk_right a b)⟩),
          ((K.induce (R : Set W)).mem_edgeFinset).mpr ((K.mem_edgeFinset).mp heK), rfl⟩
      have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
      have h2 := (K.induce (R : Set W)).card_edgeFinset_le_card_choose_two
      have hcR : Fintype.card (R : Set W) = R.card :=
        (Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)).trans (Fintype.card_coe R)
      rw [hcR] at h2
      exact le_trans h1 h2
    have hK_eq : K.edgeFinset.card = N.card + E_NN.card + E_NR.card + E_RR.card := by
      have hE : (K.edgeFinset.filter fun e => v ∉ e).card = E_no_v.card := rfl
      omega
    have hN_lo : 11 ≤ N.card := by rw [K.card_neighborFinset_eq_degree]; exact hv
    have hN_hi : N.card ≤ 14 := by omega
    rw [Nat.choose_two_right] at hRR_bd
    by_cases h11 : N.card = 11
    · have hR : R.card ≤ 3 := by omega
      have hNR1 : E_NR.card ≤ 33 := by
        have hmul := Nat.mul_le_mul_left 11 hR; rw [← h11] at hmul; omega
      have hRR1 : E_RR.card ≤ 3 := by
        have hmul := Nat.mul_le_mul hR (by omega : R.card - 1 ≤ 2); omega
      omega
    · by_cases h12 : N.card = 12
      · have hR : R.card ≤ 2 := by omega
        have hNR1 : E_NR.card ≤ 24 := by
          have hmul := Nat.mul_le_mul_left 12 hR; rw [← h12] at hmul; omega
        have hRR1 : E_RR.card ≤ 1 := by
          have hmul := Nat.mul_le_mul hR (by omega : R.card - 1 ≤ 1); omega
        omega
      · by_cases h13 : N.card = 13
        · have hR : R.card ≤ 1 := by omega
          have hNR1 : E_NR.card ≤ 13 := by
            have hmul := Nat.mul_le_mul_left 13 hR; rw [← h13] at hmul; omega
          have hRR1 : E_RR.card = 0 := by
            have : R.card - 1 = 0 := by omega
            rw [this, Nat.mul_zero, Nat.zero_div] at hRR_bd; omega
          omega
        · have h14 : N.card = 14 := by omega
          have hR : R.card = 0 := by omega
          have hNR1 : E_NR.card = 0 := by
            rw [hR, Nat.mul_zero] at hNR_bd; omega
          have hRR1 : E_RR.card = 0 := by
            rw [hR, Nat.zero_mul, Nat.zero_div] at hRR_bd; omega
          omega

end
end KGLow
