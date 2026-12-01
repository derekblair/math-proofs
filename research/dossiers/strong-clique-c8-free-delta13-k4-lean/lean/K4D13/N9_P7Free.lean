module

public import K4D13.P7Free_N7
public import KGLow.K4_PathFree
public import KGen.CCKP43M.Defs_B

/-!
  #2b `K4D13.N9_P7Free`: **Theorem 3.2** (`c8free_n_le_9_edges_le_29`: `ex(9, C_8) ≤ 29`
  via `P_7`-free neighborhood counting and `p7free_n7_edges_le_15`).
-/

namespace K4D13

open SimpleGraph KGen KGLow

@[expose] public section

/-- **Theorem 3.2 (`ex(9, C_8) ≤ 29`):** Every `C_8`-free finite simple graph `K` on
`≤ 9` vertices satisfies `|E(K)| ≤ 29`. -/
theorem c8free_n_le_9_edges_le_29 {W : Type*} [Fintype W] [DecidableEq W]
    (K : SimpleGraph W) [DecidableRel K.Adj]
    (hn : Fintype.card W ≤ 9)
    (hC8 : ¬ ∃ (u : W) (p : K.Walk u u), p.IsCycle ∧ p.length = 8) :
    K.edgeFinset.card ≤ 29 := by
  by_cases hdeg6 : ∀ v : W, K.degree v ≤ 6
  · have hsum := K.sum_degrees_eq_twice_card_edges
    have hle : ∑ v : W, K.degree v ≤ Fintype.card W * 6 := by
      calc ∑ v : W, K.degree v ≤ ∑ _v : W, 6 := Finset.sum_le_sum fun v _ => hdeg6 v
        _ = Fintype.card W * 6 := by simp
    omega
  · simp only [not_forall, not_le] at hdeg6
    obtain ⟨v, hv⟩ := hdeg6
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
      have hmem_Q : ∀ w ∈ Q', w ∈ N := fun w hw => by
        obtain ⟨y, _, hy⟩ := List.mem_map.mp hw; exact hy ▸ y.2
      have hhead : K.Adj v (Q'.head hQ'_ne) :=
        (K.mem_neighborFinset v _).mp (hmem_Q _ (List.head_mem hQ'_ne))
      have hlast : K.Adj (Q'.getLast hQ'_ne) v :=
        ((K.mem_neighborFinset v _).mp (hmem_Q _ (List.getLast_mem hQ'_ne))).symm
      obtain ⟨u₀, p, hp, hplen⟩ := KGen.CCKP43M.glue_path_cycle Q' [v]
        (by simp [hQ'_len]) (List.head?_eq_some_head hQ'_ne) (List.getLast?_eq_some_getLast hQ'_ne)
        hQ'.2.1 hQ'.2.2 (List.cons_ne_nil v []) (List.nodup_singleton v) (List.isChain_singleton v)
        (fun q hq => by simp only [List.mem_singleton] at hq; rwa [hq])
        hlast hhead
      exact hC8 ⟨u₀, p, hp, by simp only [List.length_singleton, hQ'_len] at hplen; exact hplen⟩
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
    have hN_lo : 7 ≤ N.card := by rw [K.card_neighborFinset_eq_degree]; exact hv
    have hN_hi : N.card ≤ 8 := by omega
    rw [Nat.choose_two_right] at hRR_bd
    have hcN : Fintype.card (N : Set W) = N.card :=
      (Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)).trans (Fintype.card_coe N)
    by_cases h7 : N.card = 7
    · have hJN := p7free_n7_edges_le_15 JN (hcN.trans h7) hP7_free
      have hR : R.card ≤ 1 := by omega
      have hNR1 : E_NR.card ≤ 7 := by
        have hmul := Nat.mul_le_mul_left 7 hR; rw [← h7] at hmul; omega
      have hRR1 : E_RR.card = 0 := by
        have : R.card - 1 = 0 := by omega
        rw [this, Nat.mul_zero, Nat.zero_div] at hRR_bd; omega
      omega
    · have h8 : N.card = 8 := by omega
      have hJN := two_mul_card_edges_le_of_no_path (by decide : 2 ≤ 7) N.card JN hcN hP7_free
      have hR : R.card = 0 := by omega
      have hNR1 : E_NR.card = 0 := by rw [hR, Nat.mul_zero] at hNR_bd; omega
      have hRR1 : E_RR.card = 0 := by rw [hR, Nat.zero_mul, Nat.zero_div] at hRR_bd; omega
      omega

end
end K4D13
