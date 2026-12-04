module

public import K4D9W61.Bridge
public import K4D9S.Graph
import K4D9T3.T572
import K4D9W61.J.E3_0
import K4D9W61.J.E3_1
import K4D9W61.J.E3_2
import K4D9W61.J.E3_3
import K4D9W61.J.E3_4
import K4D9W61.J.E3_5
import K4D9W61.J.E3_6
import K4D9W61.J.E3_7
import K4D9W61.J.E3_8
import K4D9W61.J.E3_9
import K4D9W61.J.E3_10
import K4D9W61.J.E3_11
import K4D9W61.J.E3_12
import K4D9W61.J.E3_13
import K4D9W61.J.E3_14
import K4D9W61.J.E3_15
import K4D9W61.J.E3_16
import K4D9W61.J.E3_17
import K4D9W61.J.E3_18
import K4D9W61.J.E3_19
import K4D9W61.J.E3_20
import K4D9W61.J.E3_21
import K4D9W61.J.E3_22
import K4D9W61.J.E3_23
import K4D9W61.J.E3_24
import K4D9W61.J.E3_25
import K4D9W61.J.E3_26
import K4D9W61.J.E3_27
import K4D9W61.J.E3_28
import K4D9W61.J.E3_29
import K4D9W61.J.E3_30
import K4D9W61.J.E3_31
import K4D9W61.J.E3_32
import K4D9W61.J.E3_33
import K4D9W61.J.E3_34
import K4D9W61.J.E3_35
import K4D9W61.J.E3_36
import K4D9W61.J.E3_37
import K4D9W61.J.E3_38
import K4D9W61.J.E3_39
import K4D9W61.J.E3_40
import K4D9W61.J.E3_41
import K4D9W61.J.E3_42
import K4D9W61.J.E3_43
import K4D9W61.J.E3_44
import K4D9W61.J.E3_45
import K4D9W61.J.E3_46
import K4D9W61.J.E3_47
import K4D9W61.J.E3_48
import K4D9W61.J.E3_49
import K4D9W61.J.E3_50
import K4D9W61.J.E3_51
import K4D9W61.J.E3_52
import K4D9W61.J.E3_53
import K4D9W61.J.E3_54
import K4D9W61.J.E3_55
import K4D9W61.J.E3_56
import K4D9W61.J.E3_57
import K4D9W61.J.E3_58
import K4D9W61.J.E3_59
import K4D9W61.J.E3_60
import K4D9W61.J.E3_61
import K4D9W61.J.E3_62
import K4D9W61.J.E3_63
import K4D9W61.J.E3_64
import K4D9W61.J.E3_65
import K4D9W61.J.E3_66

/-!
  `K4D9W61.B3`: **cell (6,1) at Δ = 9, band E = 3** (E = number of C-edges avoiding U; w61d9/s61b.py, gen61e.py,
  mkband61.py; native, Neon review pending). T = 1 ⇒ the exterior C-edges lie on 3 vertices (`wset_le3`), here a C-triangle
  Q = K3; Σ n ≥ 25 + |F|; the tree `K4D9T3.w6_` closes by W60Closes, K4PCap and the 67 genU(6) jobs
  (K4D9U6 certificates, `K4D9W61.J.E3_*`).
-/

@[expose] public section
namespace K4D9W61
open SimpleGraph KGen KGLow K4D10M K4D10G.Cell43 K4D10F K4D10W

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- **Cell (6,1) at Δ = 9, band E = 3.** -/
theorem cell61_e3 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9) (U : Finset V) (hU : U.card = 6)
    (ht : compHalfSum (edgeInducedGraph G C hC.1) U = 1)
    (hE : (C.filter fun e => ∀ v ∈ e, v ∉ U).card = 3) : C.card ≤ 42 := by
  by_contra hgt
  push Not at hgt
  let _ : DecidableRel (edgeInducedGraph G C hC.1).Adj := Classical.decRel _
  have hloop : ∀ v, s(v, v) ∉ C := fun v h => G.loopless.irrefl _ (hC.1 _ h)
  obtain ⟨e, einj, eU, i01, i02, i12⟩ := k3_label C U hloop (wset_le3 G C hC.1 U ht) hE
  have hcQ := cQ_k3 (Cs := edgeInducedGraph G C hC.1) C (fun _ _ => Iff.rfl) hloop e i01 i02 i12
  have hA := acct3W C U
  have hI := inK_le_inducedW G C hC.1 U
  have h2E := two_le_sum G U
  have hsE := Finset.sum_le_sum (s := U) fun x _ => edgesAt_le G U x
  have hN : ∀ x, (extNbrs C U x).card + (U.filter (G.Adj x)).card ≤ 9 := fun x => by
    have hdis : Disjoint (extNbrs C U x) (U.filter (G.Adj x)) :=
      Finset.disjoint_left.2 fun w h1 h2 => (Finset.mem_filter.1 h1).2.1 (Finset.mem_filter.1 h2).1
    have e := Finset.card_union_add_card_inter (extNbrs C U x) (U.filter (G.Adj x))
    rw [Finset.disjoint_iff_inter_eq_empty.1 hdis, Finset.card_empty] at e
    have hs : extNbrs C U x ∪ U.filter (G.Adj x) ⊆ G.neighborFinset x := fun w hw => by
      rcases Finset.mem_union.1 hw with h | h
      · exact (G.mem_neighborFinset x w).2 (G.mem_edgeSet.1 (hC.1 _ (Finset.mem_filter.1 h).2.2))
      · exact (G.mem_neighborFinset x w).2 (Finset.mem_filter.1 h).2
    have := Finset.card_le_card hs
    rw [G.card_neighborFinset_eq_degree] at this
    have := hdeg x
    omega
  let nf : V → ℕ := fun x => (extNbrs C U x).card
  let LU : List V := sortRel (fun x y => nf y ≤ nf x) U.toList
  have hL_perm : List.Perm LU U.toList := sortRel_perm _ _
  have hL_nd : LU.Nodup := hL_perm.nodup_iff.mpr U.nodup_toList
  have hL_len : LU.length = 6 := by rw [hL_perm.length_eq, Finset.length_toList, hU]
  have hL_mem : ∀ x, x ∈ LU ↔ x ∈ U := fun x => by rw [hL_perm.mem_iff, Finset.mem_toList]
  have hL_pair : LU.Pairwise (fun x y => nf y ≤ nf x) :=
    sortRel_pairwise (fun x y => Nat.le_total (nf y) (nf x)) (fun _ _ _ h1 h2 => Nat.le_trans h2 h1) _
  let u : Fin 6 → V := fun i => LU[i.1]'(by omega)
  have hu_mem : ∀ a, u a ∈ U := fun a => (hL_mem _).mp (List.getElem_mem _)
  have hu_inj : Function.Injective u := fun a b h =>
    Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp h)
  have hanti : Antitone (fun i => nf (u i)) := by
    intro i j hij
    rcases eq_or_lt_of_le hij with h | h
    · rw [h]
    · exact List.pairwise_iff_getElem.mp hL_pair i.1 j.1 (by omega) (by omega) h
  have hUimg : Finset.univ.image u = U := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx; exact hu_mem a
    · rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin, hU]
  have hsum : ∀ f : V → ℕ, ∑ x ∈ U, f x = ∑ i : Fin 6, f (u i) := fun f => by
    rw [← hUimg, Finset.sum_image (fun a _ b _ h => hu_inj h)]
  rw [hsum] at hA h2E hsE
  rw [hsum] at hsE
  rw [Fin.sum_univ_six] at hA h2E hsE
  rw [Fin.sum_univ_six] at hsE
  have hs : ∀ i j, K4D9X.bInd G u i j = K4D9X.bInd G u j i := fun i j => by
    unfold K4D9X.bInd; simp only [G.adj_comm]
  have hd : ∀ i, K4D9X.bInd G u i i = 1 := fun i => by unfold K4D9X.bInd; simp
  have hb : ∀ i j, K4D9X.bInd G u i j = 0 ∨ K4D9X.bInd G u i j = 1 := fun i j => by
    unfold K4D9X.bInd; split_ifs <;> simp
  have q : ∀ i j, K4D9X.bInd G u i j ≤ 1 := fun i j => (hb i j).elim (fun h => h ▸ Nat.zero_le 1) (fun h => h.le)
  have E0 := K4D9X.degU G U u hu_inj hUimg 0
  rw [Fin.sum_univ_six, hd 0] at E0
  have N0 := hN (u 0)
  have E1 := K4D9X.degU G U u hu_inj hUimg 1
  rw [Fin.sum_univ_six, hs 1 0, hd 1] at E1
  have N1 := hN (u 1)
  have E2 := K4D9X.degU G U u hu_inj hUimg 2
  rw [Fin.sum_univ_six, hs 2 0, hs 2 1, hd 2] at E2
  have N2 := hN (u 2)
  have E3 := K4D9X.degU G U u hu_inj hUimg 3
  rw [Fin.sum_univ_six, hs 3 0, hs 3 1, hs 3 2, hd 3] at E3
  have N3 := hN (u 3)
  have E4 := K4D9X.degU G U u hu_inj hUimg 4
  rw [Fin.sum_univ_six, hs 4 0, hs 4 1, hs 4 2, hs 4 3, hd 4] at E4
  have N4 := hN (u 4)
  have E5 := K4D9X.degU G U u hu_inj hUimg 5
  rw [Fin.sum_univ_six, hs 5 0, hs 5 1, hs 5 2, hs 5 3, hs 5 4, hd 5] at E5
  have N5 := hN (u 5)
  refine K4D9T3.w6_ (n := fun i => (extNbrs C U (u i)).card) ⟨K4D9X.w60Closes_of_graph G hC8 C hC U u hu_mem hu_inj,
    K4D9S.k4c_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg, K4D9S.k3c_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg,
    hb, hs, hd, (q 0 1), (q 0 2), (q 0 3), (q 0 4), (q 0 5), (q 1 2), (q 1 3), (q 1 4), (q 1 5), (q 2 3), (q 2 4), (q 2 5), (q 3 4), (q 3 5), (q 4 5), ?_,
    (by clear * - E0 N0; beta_reduce; omega), (by clear * - E1 N1; beta_reduce; omega), (by clear * - E2 N2; beta_reduce; omega), (by clear * - E3 N3; beta_reduce; omega), (by clear * - E4 N4; beta_reduce; omega), (by clear * - E5 N5; beta_reduce; omega),
    (hanti (by decide : (0 : Fin 6) ≤ 1)), (hanti (by decide : (1 : Fin 6) ≤ 2)), (hanti (by decide : (2 : Fin 6) ≤ 3)), (hanti (by decide : (3 : Fin 6) ≤ 4)), (hanti (by decide : (4 : Fin 6) ≤ 5)),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_0 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1)] [5, 5, 4, 4, 4, 4] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_1 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5)] [6, 6, 5, 4, 2, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_2 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4)] [7, 6, 5, 4, 2, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_3 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 4), (3, 5)] [6, 6, 5, 4, 2, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_4 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 5), (3, 4)] [6, 6, 5, 4, 2, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_5 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (2, 4), (2, 5), (3, 4), (3, 5)] [7, 6, 5, 4, 2, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_6 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)] [7, 6, 5, 4, 3, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_7 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)] [7, 6, 6, 5, 3, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_8 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (4, 5)] [7, 6, 5, 4, 3, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_9 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (2, 4), (3, 4), (3, 5), (4, 5)] [7, 6, 5, 5, 3, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_10 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 4), (2, 4), (3, 4), (3, 5), (4, 5)] [6, 6, 5, 5, 3, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_11 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)] [7, 6, 5, 5, 3, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_12 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (4, 5)] [7, 6, 5, 5, 3, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_13 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (2, 4), (2, 5), (3, 4), (4, 5)] [6, 6, 5, 5, 3, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_14 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (1, 5), (2, 3), (2, 4), (3, 4), (4, 5)] [6, 6, 5, 5, 3, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_15 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)] [6, 6, 5, 5, 3, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_16 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 5), (2, 5), (3, 5)] [6, 5, 5, 4, 3, 1] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_17 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 5), (2, 5), (3, 5), (4, 5)] [6, 5, 5, 5, 4, 1] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_18 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 5), (2, 5), (4, 5)] [6, 5, 5, 4, 4, 2] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_19 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 4), (2, 5), (3, 4), (3, 5)] [6, 6, 5, 4, 2, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_20 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)] [7, 6, 6, 5, 3, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_21 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (4, 5)] [6, 6, 5, 4, 3, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_22 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 4), (1, 5), (2, 4), (3, 4), (3, 5), (4, 5)] [6, 6, 5, 5, 3, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_23 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 4), (2, 4), (3, 4), (3, 5), (4, 5)] [6, 6, 5, 5, 3, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_24 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (4, 5)] [6, 6, 5, 5, 3, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_25 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (2, 4), (2, 5), (3, 4), (4, 5)] [6, 6, 5, 5, 3, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_26 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (1, 4), (1, 5), (2, 3), (2, 4), (3, 4), (4, 5)] [6, 6, 5, 5, 3, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_27 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 5), (3, 5)] [6, 5, 5, 4, 3, 1] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_28 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 5), (4, 5)] [6, 5, 5, 4, 4, 2] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_29 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)] [6, 6, 5, 5, 3, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_30 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (0, 5), (1, 5), (2, 5), (3, 5)] [6, 6, 5, 4, 3, 2] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_31 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (0, 5), (1, 5), (2, 5), (4, 5)] [6, 5, 5, 4, 4, 2] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_32 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (1, 5), (2, 5), (3, 5)] [6, 6, 5, 4, 3, 2] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_33 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 3), (1, 5), (2, 5), (4, 5)] [6, 5, 5, 4, 4, 2] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_34 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)] [7, 6, 6, 5, 3, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_35 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)] [7, 6, 6, 5, 3, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_36 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (2, 4), (2, 5), (3, 4), (4, 5)] [6, 6, 5, 4, 3, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_37 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (2, 4), (3, 4), (3, 5), (4, 5)] [6, 6, 5, 5, 3, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_38 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5)] [7, 6, 6, 5, 3, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_39 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (2, 3), (2, 4), (3, 4), (3, 5), (4, 5)] [7, 6, 6, 5, 3, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_40 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (2, 3), (2, 4), (3, 4), (4, 5)] [6, 6, 5, 4, 3, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_41 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4)] [7, 6, 5, 4, 3, 1] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_42 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)] [6, 6, 5, 4, 3, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_43 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)] [6, 6, 5, 5, 3, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_44 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 4), (0, 5), (1, 5), (2, 5), (3, 5)] [6, 5, 5, 4, 4, 2] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_45 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 4), (0, 5), (1, 5), (2, 5), (3, 5), (4, 5)] [6, 5, 5, 5, 4, 3] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_46 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 4), (1, 5), (2, 5), (3, 5)] [6, 5, 5, 4, 4, 2] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_47 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 5), (1, 2), (1, 5), (2, 5), (3, 5)] [7, 6, 5, 4, 3, 2] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_48 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 5), (1, 2), (1, 5), (2, 5), (3, 5), (4, 5)] [6, 6, 5, 4, 4, 2] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_49 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 5), (1, 2), (1, 5), (3, 5), (4, 5)] [6, 5, 5, 4, 4, 2] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_50 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 5), (1, 2), (3, 5), (4, 5)] [6, 5, 5, 4, 4, 2] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_51 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (0, 5), (1, 5), (2, 5), (3, 5), (4, 5)] [6, 5, 5, 5, 4, 3] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_52 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 2), (1, 2), (3, 5), (4, 5)] [5, 5, 5, 4, 4, 2] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_53 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (2, 4), (2, 5), (3, 4), (4, 5)] [6, 6, 5, 5, 3, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_54 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 3), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)] [6, 6, 5, 5, 3, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_55 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 1), (0, 5), (1, 5), (2, 3), (2, 5), (3, 5), (4, 5)] [6, 6, 5, 5, 4, 3] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_56 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (3, 4)] [6, 6, 5, 4, 2, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_57 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 5), (3, 5)] [6, 6, 5, 4, 3, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_58 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 5), (3, 5), (4, 5)] [6, 6, 5, 5, 3, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_59 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 5), (4, 5)] [6, 6, 5, 4, 3, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_60 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (3, 5), (4, 5)] [6, 6, 5, 5, 4, 1] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_61 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (2, 5), (3, 5), (4, 5)] [6, 6, 5, 5, 3, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_62 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 2), (0, 5), (1, 3), (1, 5), (2, 5), (3, 5), (4, 5)] [6, 6, 5, 5, 4, 3] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_63 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 5)] [6, 6, 6, 5, 4, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_64 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 5), (4, 5)] [6, 6, 6, 5, 4, 1] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_65 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (4, 5)] [6, 6, 6, 5, 4, 0] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5))),
    (fun h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 => K4D9W61.J.e3_66 (hyp_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg e 3 [(0, 1), (0, 2), (1, 2)] einj eU hcQ
      (by decide) [(0, 3), (0, 5), (1, 2), (1, 5), (2, 5), (3, 5), (4, 5)] [6, 6, 5, 5, 4, 3] (bits_all _ hs _ (by rw [h01]; decide) (by rw [h02]; decide) (by rw [h03]; decide) (by rw [h04]; decide) (by rw [h05]; decide) (by rw [h12]; decide) (by rw [h13]; decide) (by rw [h14]; decide) (by rw [h15]; decide) (by rw [h23]; decide) (by rw [h24]; decide) (by rw [h25]; decide) (by rw [h34]; decide) (by rw [h35]; decide) (by rw [h45]; decide))
      (by decide) (fun x hx => by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> first | simpa using m0 | simpa using m1 | simpa using m2 | simpa using m3 | simpa using m4 | simpa using m5)))⟩
  beta_reduce
  clear * - hgt hA hE hI h2E hsE E0 E1 E2 E3 E4 E5
  omega

end K4D9W61
end
