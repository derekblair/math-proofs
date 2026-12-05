module

public import K4D9W61.Bridge
public import K4D9S.Graph
import K4D9T3.T572
import K4D9W61.S3_0
import K4D9W61.S3_1
import K4D9W61.S3_2
import K4D9W61.S3_3
import K4D9W61.S3_4
import K4D9W61.S3_5
import K4D9W61.S3_6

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
    (sl3_0 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_1 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_2 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_3 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_4 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_5 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_6 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_7 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_8 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_9 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_10 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_11 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_12 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_13 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_14 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_15 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_16 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_17 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_18 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_19 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_20 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_21 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_22 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_23 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_24 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_25 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_26 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_27 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_28 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_29 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_30 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_31 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_32 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_33 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_34 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_35 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_36 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_37 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_38 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_39 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_40 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_41 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_42 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_43 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_44 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_45 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_46 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_47 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_48 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_49 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_50 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_51 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_52 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_53 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_54 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_55 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_56 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_57 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_58 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_59 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_60 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_61 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_62 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_63 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_64 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_65 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs),
    (sl3_66 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ hs)⟩
  beta_reduce
  clear * - hgt hA hE hI h2E hsE E0 E1 E2 E3 E4 E5
  omega

end K4D9W61
end
