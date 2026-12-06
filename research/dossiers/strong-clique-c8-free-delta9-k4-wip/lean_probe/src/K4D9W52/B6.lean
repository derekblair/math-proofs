module

public import K4D9W52.Bridge
public import K4D9W52.Ext
public import K4D9Y.Graph
import K4D9YE6.T41
import K4D9W52.J.e6_0_K3
import K4D9W52.J.e6_0_P3
import K4D9W52.J.e6_1_K3
import K4D9W52.J.e6_1_P3
import K4D9W52.J.e6_2_K3
import K4D9W52.J.e6_2_P3
import K4D9W52.J.e6_3_K3
import K4D9W52.J.e6_3_P3
import K4D9W52.J.e6_4_K3
import K4D9W52.J.e6_4_P3
import K4D9W52.J.e6_5_K3
import K4D9W52.J.e6_5_P3

/-!
  `K4D9W52.B6`: **cell (5,2) at Δ = 9, band E = 6** (E = number of C-edges avoiding U; w52d9/s52c.py,
  gen52e.py, mkband52.py; native, Neon review pending). T = 2: the exterior gives a labelled induced P3 or K3 (`path_label`, |W| ≤ 6);
  Σ n ≥ 27 + |F|; the tree `K4D9YE6.w5_` closes by W50Closes, K4PCap and the genU(5) jobs (K4D9U5 certificates,
  `K4D9W52.J.e6_*`).
-/

@[expose] public section
namespace K4D9W52
open SimpleGraph KGen KGLow K4D10M K4D10G.Cell43 K4D10F K4D10W K4D9P.Cell43

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- **Cell (5,2) at Δ = 9, band E = 6.** -/
theorem cell52_e6 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9) (U : Finset V) (hU : U.card = 5)
    (ht : compHalfSum (edgeInducedGraph G C hC.1) U = 2)
    (hE : (C.filter fun e => ∀ v ∈ e, v ∉ U).card = 6) : C.card ≤ 42 := by
  by_contra hgt
  push Not at hgt
  let _ : DecidableRel (edgeInducedGraph G C hC.1).Adj := Classical.decRel _
  have hloop : ∀ v, s(v, v) ∉ C := fun v h => G.loopless.irrefl _ (hC.1 _ h)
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
  have hL_len : LU.length = 5 := by rw [hL_perm.length_eq, Finset.length_toList, hU]
  have hL_mem : ∀ x, x ∈ LU ↔ x ∈ U := fun x => by rw [hL_perm.mem_iff, Finset.mem_toList]
  have hL_pair : LU.Pairwise (fun x y => nf y ≤ nf x) :=
    sortRel_pairwise (fun x y => Nat.le_total (nf y) (nf x)) (fun _ _ _ h1 h2 => Nat.le_trans h2 h1) _
  let u : Fin 5 → V := fun i => LU[i.1]'(by omega)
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
  have hsum : ∀ f : V → ℕ, ∑ x ∈ U, f x = ∑ i : Fin 5, f (u i) := fun f => by
    rw [← hUimg, Finset.sum_image (fun a _ b _ h => hu_inj h)]
  rw [hsum] at hA h2E hsE
  rw [hsum] at hsE
  rw [Fin.sum_univ_five] at hA h2E hsE
  rw [Fin.sum_univ_five] at hsE
  have hs : ∀ i j, K4D9V.bInd G u i j = K4D9V.bInd G u j i := fun i j => by
    unfold K4D9V.bInd; simp only [G.adj_comm]
  have hd : ∀ i, K4D9V.bInd G u i i = 1 := fun i => by unfold K4D9V.bInd; simp
  have hb : ∀ i j, K4D9V.bInd G u i j = 0 ∨ K4D9V.bInd G u i j = 1 := fun i j => by
    unfold K4D9V.bInd; split_ifs <;> simp
  have q : ∀ i j, K4D9V.bInd G u i j ≤ 1 := fun i j => (hb i j).elim (fun h => h ▸ Nat.zero_le 1) (fun h => h.le)
  have E0 := K4D9V.degU G U u hu_inj hUimg 0
  rw [Fin.sum_univ_five, hd 0] at E0
  have N0 := hN (u 0)
  have E1 := K4D9V.degU G U u hu_inj hUimg 1
  rw [Fin.sum_univ_five, hs 1 0, hd 1] at E1
  have N1 := hN (u 1)
  have E2 := K4D9V.degU G U u hu_inj hUimg 2
  rw [Fin.sum_univ_five, hs 2 0, hs 2 1, hd 2] at E2
  have N2 := hN (u 2)
  have E3 := K4D9V.degU G U u hu_inj hUimg 3
  rw [Fin.sum_univ_five, hs 3 0, hs 3 1, hs 3 2, hd 3] at E3
  have N3 := hN (u 3)
  have E4 := K4D9V.degU G U u hu_inj hUimg 4
  rw [Fin.sum_univ_five, hs 4 0, hs 4 1, hs 4 2, hs 4 3, hd 4] at E4
  have N4 := hN (u 4)
  obtain ⟨e, einj, eU, i01, i12⟩ := path_label C U hloop (K4D9W61.Comp.wset_le6 G C hC.1 U ht) (by omega)
  by_cases i02 : s(e 0, e 2) ∈ C
  · have hcQ := K4D9W61.cQ_k3 (Cs := edgeInducedGraph G C hC.1) C (fun _ _ => Iff.rfl) hloop e i01 i02 i12
    have hcQ' : ∀ a < 3, ∀ b < 3, ((edgeInducedGraph G C hC.1).Adj (e a) (e b) ↔ K4D9C5.adjQ [(0, 1), (0, 2), (1, 2)] a b = true) := hcQ
    refine K4D9YE6.w5_ (n := fun i => (extNbrs C U (u i)).card) ⟨K4D9V.w50Closes_of_graph G hC8 C hC U u hu_mem hu_inj,
      K4D9Y.k4c_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg, K4D9Y.k3c_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg,
      hb, hs, hd, (q 0 1), (q 0 2), (q 0 3), (q 0 4), (q 1 2), (q 1 3), (q 1 4), (q 2 3), (q 2 4), (q 3 4), ?_,
      (by clear * - E0 N0; beta_reduce; omega), (by clear * - E1 N1; beta_reduce; omega), (by clear * - E2 N2; beta_reduce; omega), (by clear * - E3 N3; beta_reduce; omega), (by clear * - E4 N4; beta_reduce; omega),
      (hanti (by decide : (0 : Fin 5) ≤ 1)), (hanti (by decide : (1 : Fin 5) ≤ 2)), (hanti (by decide : (2 : Fin 5) ≤ 3)), (hanti (by decide : (3 : Fin 5) ≤ 4)),
      (K4D9W52.J.e6_0_K3 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ'),
      (K4D9W52.J.e6_1_K3 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ'),
      (K4D9W52.J.e6_2_K3 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ'),
      (K4D9W52.J.e6_3_K3 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ'),
      (K4D9W52.J.e6_4_K3 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ'),
      (K4D9W52.J.e6_5_K3 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ')⟩
    beta_reduce
    clear * - hgt hA hE hI h2E hsE E0 E1 E2 E3 E4
    omega
  · have hcQ := K4D9W61.cQ_p3 (Cs := edgeInducedGraph G C hC.1) C (fun _ _ => Iff.rfl) hloop e i01 i12 i02
    have hcQ' : ∀ a < 3, ∀ b < 3, ((edgeInducedGraph G C hC.1).Adj (e a) (e b) ↔ K4D9C5.adjQ [(0, 1), (1, 2)] a b = true) := hcQ
    refine K4D9YE6.w5_ (n := fun i => (extNbrs C U (u i)).card) ⟨K4D9V.w50Closes_of_graph G hC8 C hC U u hu_mem hu_inj,
      K4D9Y.k4c_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg, K4D9Y.k3c_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg,
      hb, hs, hd, (q 0 1), (q 0 2), (q 0 3), (q 0 4), (q 1 2), (q 1 3), (q 1 4), (q 2 3), (q 2 4), (q 3 4), ?_,
      (by clear * - E0 N0; beta_reduce; omega), (by clear * - E1 N1; beta_reduce; omega), (by clear * - E2 N2; beta_reduce; omega), (by clear * - E3 N3; beta_reduce; omega), (by clear * - E4 N4; beta_reduce; omega),
      (hanti (by decide : (0 : Fin 5) ≤ 1)), (hanti (by decide : (1 : Fin 5) ≤ 2)), (hanti (by decide : (2 : Fin 5) ≤ 3)), (hanti (by decide : (3 : Fin 5) ≤ 4)),
      (K4D9W52.J.e6_0_P3 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ'),
      (K4D9W52.J.e6_1_P3 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ'),
      (K4D9W52.J.e6_2_P3 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ'),
      (K4D9W52.J.e6_3_P3 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ'),
      (K4D9W52.J.e6_4_P3 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ'),
      (K4D9W52.J.e6_5_P3 G hC8 C hC hdeg U u hu_mem hu_inj hUimg e einj eU hcQ')⟩
    beta_reduce
    clear * - hgt hA hE hI h2E hsE E0 E1 E2 E3 E4
    omega

end K4D9W52
end
