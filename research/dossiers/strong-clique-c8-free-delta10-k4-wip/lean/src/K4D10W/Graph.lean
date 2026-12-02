module

public import K4D10W.Abs
public import K4D10W.Close
public import KGLow.Staircase_Expand
public import KGLow.Step5Bipartite_Sharp
public import K4D10F.Cell51

/-!
  `K4D10W.Graph`: **cell (7, 0) at Δ = 10** (PROOF §M; native, Neon review pending). Sort `U` by `n_x = |extNbrs|`,
  take non-edge indicators `bInd`, derive Σ n ≥ 29 + |F| (|C| ≤ e(G[U]) + Σ n, 2 e(G[U]) ≤ Σ deg_U) and
  n_i ≤ 4 + d_F(i) (n_x + deg_U(x) ≤ 10), and apply `K4D10W.w_abs` with `W70Closes` from the sharp lemma
  (copied from `K4D11.W70Graph`) and the class closers of `K4D10W.Close`.
-/

@[expose] public section
namespace K4D10W
open SimpleGraph KGen KGLow K4D10M K4D10G.Cell43 K4D10F

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
lemma edgeWeight_eq_one_add (G : SimpleGraph V) [DecidableRel G.Adj] (u : Fin 7 → V) (a b : Fin 7) :
    KGLow.edgeWeight G u a b = 1 + bInd G u a b := by
  unfold KGLow.edgeWeight bInd; split_ifs <;> rfl

omit [Fintype V] [DecidableEq V] in
lemma bInd_eq_one_iff (G : SimpleGraph V) [DecidableRel G.Adj] (u : Fin 7 → V) (i j : Fin 7) :
    bInd G u i j = 1 ↔ ¬ G.Adj (u i) (u j) := bInd_one

/-- `W70Closes` from `C₈`-freeness (weight-8 cycle + SDR ⇒ `C₈`). -/
theorem w70Closes_of_graph (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C) (U : Finset V)
    (u : Fin 7 → V) (hu_mem : ∀ a, u a ∈ U) (hu_inj : Function.Injective u) :
    W70Closes (bInd G u) (fun i => (extNbrs C U (u i)).card) := by
  intro L hL cyc hcyc eL hnd hlen hmem hcap
  let c : SimpleCycle 7 L := ⟨hL, cyc, hcyc⟩
  have hbsum : ∀ i : Fin L, bInd G u (cyc i) (cyc (succMod L (by omega) i)) =
      if i ∈ eL.toFinset then 1 else 0 := by
    intro i
    simp only [List.mem_toFinset]
    by_cases h : i ∈ eL
    · rw [if_pos h]; exact (hmem i).1 h
    · rw [if_neg h]
      have h' := (hmem i).not.1 h
      unfold bInd at h' ⊢; split_ifs at h' ⊢ <;> simp_all
  have hwt : cycWt (edgeWeight G u) c = 2 * 4 := by
    unfold cycWt
    simp only [edgeWeight_eq_one_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    have h2 : ∑ i : Fin L, bInd G u (c.f i) (c.f (succMod L (Nat.lt_of_lt_of_le (by decide) c.hL) i)) =
        eL.length := by
      rw [Finset.sum_congr rfl (fun i _ => hbsum i), Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.univ_inter, List.toFinset_card_of_nodup hnd]
      simp
    rw [h2]; omega
  refine hC8 (c2k_of_simpleCycle_2k_list G U (k := 4) (by decide) (by decide : 1 ≤ 7) u hu_mem hu_inj
    c hwt eL hnd (fun i => (hmem i).trans (bInd_eq_one_iff G u _ _)) ?_)
  intro t ht
  obtain ⟨hx3, hy3⟩ := hcap t ht
  dsimp only at hx3 hy3
  have hne : u (cyc eL[t]) ≠ u (cyc (succMod L (by omega) eL[t])) := fun h =>
    succMod_ne (by omega) eL[t] (hcyc (hu_inj h)).symm
  have hnadj : ¬ G.Adj (u (cyc eL[t])) (u (cyc (succMod L (by omega) eL[t]))) :=
    (bInd_eq_one_iff G u _ _).1 ((hmem _).1 (List.getElem_mem ht))
  have hsh := common_neighbors_ge_of_nonadj_sharp (by decide : 3 ≤ 4) hC8 hC
    (hu_mem (cyc eL[t])) (hu_mem (cyc (succMod L (by omega) eL[t]))) hne hnadj
    (A_x := extNbrs C U (u (cyc eL[t]))) (A_y := extNbrs C U (u (cyc (succMod L (by omega) eL[t]))))
    (Finset.disjoint_left.mpr fun a ha => (Finset.mem_filter.mp ha).2.1)
    (Finset.disjoint_left.mpr fun a ha => (Finset.mem_filter.mp ha).2.1)
    (fun a ha => (Finset.mem_filter.mp ha).2.2) (fun a ha => (Finset.mem_filter.mp ha).2.2)
  have hmin := le_min hx3 hy3
  change t + 1 ≤ ((G.neighborFinset (u (cyc eL[t])) ∩
    G.neighborFinset (u (cyc (succMod L (by omega) eL[t])))) \ U).card
  omega


/-- `|C| ≤ |C inside U| + Σ_{x∈U} n_x + |C avoiding U|` -/
theorem acct3W (C : Finset (Sym2 V)) (U : Finset V) :
    C.card ≤ (inK C U).card + ∑ x ∈ U, (extNbrs C U x).card + (C.filter fun e => ∀ v ∈ e, v ∉ U).card := by
  have hsub : C ⊆ inK C U ∪ (U.biUnion fun x => (extNbrs C U x).image fun w => s(x, w)) ∪
      C.filter fun e => ∀ v ∈ e, v ∉ U := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨he, fun v hv => ?_⟩))
        rcases Sym2.mem_iff.1 hv with rfl | rfl <;> assumption
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨a, ha, ?_⟩))
        exact Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb, he⟩, rfl⟩
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b, hb, ?_⟩))
        exact Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha, by rw [Sym2.eq_swap]; exact he⟩,
          Sym2.eq_swap⟩
      · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨he, fun v hv => ?_⟩)
        rcases Sym2.mem_iff.1 hv with rfl | rfl <;> assumption
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  refine Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)) _
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun x _ => Finset.card_image_le)

theorem ext_le_degW (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
    (U : Finset V) (x : V) : (extNbrs C U x).card ≤ G.degree x := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_le_card fun w hw => (G.mem_neighborFinset x w).2 (hC _ (Finset.mem_filter.1 hw).2.2)

theorem inK_le_inducedW (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
    (U : Finset V) : (inK C U).card ≤ (inducedEdges G U).card :=
  Finset.card_le_card fun e he => Finset.mem_filter.2
    ⟨G.mem_edgeFinset.2 (hC _ (Finset.mem_filter.1 he).1), (Finset.mem_filter.1 he).2⟩


theorem edgesAt_le (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (x : V) :
    ((inducedEdges G U).filter (fun e => x ∈ e)).card ≤ (U.filter (G.Adj x)).card := by
  refine (Finset.card_le_card (t := (U.filter (G.Adj x)).image fun y => s(x, y)) fun e he => ?_).trans
    Finset.card_image_le
  obtain ⟨he1, hx⟩ := Finset.mem_filter.1 he
  obtain ⟨hg, hin⟩ := Finset.mem_filter.1 he1
  induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := G.mem_edgeFinset.1 hg
    rcases Sym2.mem_iff.1 hx with rfl | rfl
    · exact Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hin b (Sym2.mem_mk_right _ _), hab⟩, rfl⟩
    · exact Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨hin a (Sym2.mem_mk_left _ _), hab.symm⟩, Sym2.eq_swap⟩

theorem degU (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (u : Fin 7 → V) (hu_inj : Function.Injective u)
    (hUimg : Finset.univ.image u = U) (i : Fin 7) :
    (U.filter (G.Adj (u i))).card + ∑ j, bInd G u i j = 7 := by
  have h1 : U.filter (G.Adj (u i)) = (Finset.univ.filter fun j => G.Adj (u i) (u j)).image u := by
    rw [← hUimg, Finset.filter_image]
  have h2 : ∑ j, bInd G u i j = (Finset.univ.filter fun j => ¬ G.Adj (u i) (u j)).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold bInd; split_ifs <;> simp_all
  rw [h1, Finset.card_image_of_injective _ hu_inj, h2, Finset.card_filter_add_card_filter_not, Finset.card_univ,
    Fintype.card_fin]

/-- **Cell (7, 0) at Δ = 10** (OpenCell form). -/
theorem cell70 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 10) (U : Finset V) (hU : U.card = 7)
    (ht : compHalfSum (edgeInducedGraph G C hC.1) U = 0) (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17)
    (hb0 : C.card + (inducedEdges G U).card ≤ 7 * 10 + hD 0) : C.card ≤ 49 := by
  by_contra hgt
  push Not at hgt
  have h3 := avoid_hD G hC8 C hC U 0 ht (by norm_num) hsp
  have hD0 : hD 0 = 0 := by decide
  rw [hD0] at h3
  have hA := acct3W C U
  have hI := inK_le_inducedW G C hC.1 U
  have h2E := two_le_sum G U
  have hsE := Finset.sum_le_sum (s := U) fun x _ => edgesAt_le G U x
  have hN : ∀ x, (extNbrs C U x).card + (U.filter (G.Adj x)).card ≤ 10 := fun x => by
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
  -- sort `U` by `n` (descending)
  let nf : V → ℕ := fun x => (extNbrs C U x).card
  let LU : List V := sortRel (fun x y => nf y ≤ nf x) U.toList
  have hL_perm : List.Perm LU U.toList := sortRel_perm _ _
  have hL_nd : LU.Nodup := hL_perm.nodup_iff.mpr U.nodup_toList
  have hL_len : LU.length = 7 := by rw [hL_perm.length_eq, Finset.length_toList, hU]
  have hL_mem : ∀ x, x ∈ LU ↔ x ∈ U := fun x => by rw [hL_perm.mem_iff, Finset.mem_toList]
  have hL_pair : LU.Pairwise (fun x y => nf y ≤ nf x) :=
    sortRel_pairwise (fun x y => Nat.le_total (nf y) (nf x)) (fun _ _ _ h1 h2 => Nat.le_trans h2 h1) _
  let u : Fin 7 → V := fun i => LU[i.1]'(by omega)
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
  have hsum : ∀ f : V → ℕ, ∑ x ∈ U, f x = ∑ i : Fin 7, f (u i) := fun f => by
    rw [← hUimg, Finset.sum_image (fun a _ b _ h => hu_inj h)]
  rw [hsum] at hA h2E hsE
  rw [hsum] at hsE
  rw [Fin.sum_univ_seven] at hA h2E hsE
  rw [Fin.sum_univ_seven] at hsE
  have hs : ∀ i j, bInd G u i j = bInd G u j i := fun i j => by
    unfold bInd; simp only [G.adj_comm]
  have hd : ∀ i, bInd G u i i = 1 := fun i => by unfold bInd; simp
  have hb : ∀ i j, bInd G u i j = 0 ∨ bInd G u i j = 1 := fun i j => by
    unfold bInd; split_ifs <;> simp
  have E0 := degU G U u hu_inj hUimg 0
  rw [Fin.sum_univ_seven, hd 0] at E0
  have N0 := hN (u 0)
  have E1 := degU G U u hu_inj hUimg 1
  rw [Fin.sum_univ_seven, hs 1 0, hd 1] at E1
  have N1 := hN (u 1)
  have E2 := degU G U u hu_inj hUimg 2
  rw [Fin.sum_univ_seven, hs 2 0, hs 2 1, hd 2] at E2
  have N2 := hN (u 2)
  have E3 := degU G U u hu_inj hUimg 3
  rw [Fin.sum_univ_seven, hs 3 0, hs 3 1, hs 3 2, hd 3] at E3
  have N3 := hN (u 3)
  have E4 := degU G U u hu_inj hUimg 4
  rw [Fin.sum_univ_seven, hs 4 0, hs 4 1, hs 4 2, hs 4 3, hd 4] at E4
  have N4 := hN (u 4)
  have E5 := degU G U u hu_inj hUimg 5
  rw [Fin.sum_univ_seven, hs 5 0, hs 5 1, hs 5 2, hs 5 3, hs 5 4, hd 5] at E5
  have N5 := hN (u 5)
  have E6 := degU G U u hu_inj hUimg 6
  rw [Fin.sum_univ_seven, hs 6 0, hs 6 1, hs 6 2, hs 6 3, hs 6 4, hs 6 5, hd 6] at E6
  have N6 := hN (u 6)
  refine w_abs (n := fun i => (extNbrs C U (u i)).card) (w70Closes_of_graph G hC8 C hC U u hu_mem hu_inj)
    (k4cl_of G hC8 C hC hdeg U u) (k4pcl_of G hC8 C hC hdeg U u hu_mem)
    (c5cl_of G hC8 C hC hdeg U u hu_mem hu_inj) (c1cl_of G hC8 C hC U u hu_mem hu_inj) hb hs hanti ?_
    (by clear * - E0 N0; beta_reduce; omega) (by clear * - E1 N1; beta_reduce; omega) (by clear * - E2 N2; beta_reduce; omega) (by clear * - E3 N3; beta_reduce; omega) (by clear * - E4 N4; beta_reduce; omega) (by clear * - E5 N5; beta_reduce; omega) (by clear * - E6 N6; beta_reduce; omega)
  beta_reduce
  clear * - hgt hA h3 hI h2E hsE E0 E1 E2 E3 E4 E5 E6
  simp only [nf]
  omega

end K4D10W
end
