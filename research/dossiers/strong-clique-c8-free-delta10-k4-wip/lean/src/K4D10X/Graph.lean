module

public import K4D10X.T107
public import K4D10M.Class15
public import K4D10G.Cell43.Setup
public import KGLow.Staircase_Expand
public import KGLow.Step5Bipartite_Sharp
public import K4D10W.Gen
public import Mathlib.Algebra.BigOperators.Fin

/-!
  `K4D10X.Graph`: **cells (6, 0) and (6, 1) at Δ = 10** (PROOF §D, checks/w6d.py; native, Neon review pending).
  Sort `U` by `n_x = |extNbrs|`, take non-edge indicators `bInd`, derive Σ n ≥ 32 + |F| (|C| ≤ e(G[U]) + Σ n + avoid,
  avoid ≤ hD t ≤ 3, 2 e(G[U]) ≤ Σ deg_U) and n_i ≤ 5 + d_F(i), and apply the generated tree `w6_` with `W60Closes`
  from the sharp lemma and Lemma K4P (`K4D10M.k4sl`).
-/

@[expose] public section
namespace K4D10X
open SimpleGraph KGen KGLow K4D10M K4D10G.Cell43 K4D10F K4D10W

section
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- non-edge indicator on an enumeration `u`. -/
def bInd (G : SimpleGraph V) [DecidableRel G.Adj] (u : Fin 6 → V) (i j : Fin 6) : ℕ :=
  if G.Adj (u i) (u j) then 0 else 1

theorem bInd_zero {G : SimpleGraph V} [DecidableRel G.Adj] {u : Fin 6 → V} {i j : Fin 6} :
    bInd G u i j = 0 ↔ G.Adj (u i) (u j) := by
  unfold bInd; split_ifs with h <;> simp [h]

theorem bInd_one {G : SimpleGraph V} [DecidableRel G.Adj] {u : Fin 6 → V} {i j : Fin 6} :
    bInd G u i j = 1 ↔ ¬ G.Adj (u i) (u j) := by
  unfold bInd; split_ifs with h <;> simp [h]

variable (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
  (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 10) (U : Finset V) (u : Fin 6 → V)
  (hu_mem : ∀ i, u i ∈ U) (hu_inj : Function.Injective u)

include hC hC8 hdeg in
theorem k4cl_of : K4Cl (bInd G u) (fun i => (extNbrs C U (u i)).card) := by
  intro k0 k1 k2 k3 v _ e01 e02 e03 e12 e13 e23 f0 f1 f2 f3 r0 r1 r2 r3 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 cv hs
  beta_reduce at *
  have A : ∀ {i j}, bInd G u i j = 0 → G.Adj (u i) (u j) := fun h => bInd_zero.1 h
  have N : ∀ {i j}, bInd G u i j = 1 → ¬ G.Adj (u i) (u j) := fun h => bInd_one.1 h
  have hd := hdeg (u v)
  rw [← card_neighborFinset_eq_degree] at hd
  have m0 : r0 ≤ min ((extNbrs C U (u k0)).card - 2) ((extNbrs C U (u v)).card - 2) := le_min (by omega) (by omega)
  have m1 : r1 ≤ min ((extNbrs C U (u k1)).card - 2) ((extNbrs C U (u v)).card - 2) := le_min (by omega) (by omega)
  have m2 : r2 ≤ min ((extNbrs C U (u k2)).card - 2) ((extNbrs C U (u v)).card - 2) := le_min (by omega) (by omega)
  have m3 : r3 ≤ min ((extNbrs C U (u k3)).card - 2) ((extNbrs C U (u v)).card - 2) := le_min (by omega) (by omega)
  refine free_of G hC8 (k4sl G (edgeInducedGraph G C hC.1) (sc_of G C hC) ![u k0, u k1, u k2, u k3] ?_ (u v) ?_
    (fun i => extNbrs C U (![u k0, u k1, u k2, u k3] i)) (extNbrs C U (u v))
    (fun i w hw => (Finset.mem_filter.1 hw).2.2) (fun w hw => (Finset.mem_filter.1 hw).2.2) ?_ (by simpa using cv) ?_)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> first | exact A e01 | exact (A e01).symm | exact A e02 | exact (A e02).symm | exact A e03 | exact (A e03).symm | exact A e12 | exact (A e12).symm | exact A e13 | exact (A e13).symm | exact A e23 | exact (A e23).symm
  · intro i
    fin_cases i <;> simp <;> first | exact N f0 | exact N f1 | exact N f2 | exact N f3
  · intro i
    fin_cases i <;> simp <;> first | exact c0 | exact c1 | exact c2 | exact c3
  · rw [Fin.sum_univ_four]
    show (G.neighborFinset (u v)).card <
      min ((extNbrs C U (u k0)).card - 2) ((extNbrs C U (u v)).card - 2) + min ((extNbrs C U (u k1)).card - 2) ((extNbrs C U (u v)).card - 2) + min ((extNbrs C U (u k2)).card - 2) ((extNbrs C U (u v)).card - 2) + min ((extNbrs C U (u k3)).card - 2) ((extNbrs C U (u v)).card - 2)
    omega


end

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
lemma edgeWeight_eq_one_add (G : SimpleGraph V) [DecidableRel G.Adj] (u : Fin 6 → V) (a b : Fin 6) :
    KGLow.edgeWeight G u a b = 1 + bInd G u a b := by
  unfold KGLow.edgeWeight bInd; split_ifs <;> rfl

omit [Fintype V] [DecidableEq V] in
lemma bInd_eq_one_iff (G : SimpleGraph V) [DecidableRel G.Adj] (u : Fin 6 → V) (i j : Fin 6) :
    bInd G u i j = 1 ↔ ¬ G.Adj (u i) (u j) := bInd_one

/-- `W60Closes` from `C₈`-freeness (weight-8 cycle + SDR ⇒ `C₈`). -/
theorem w60Closes_of_graph (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C) (U : Finset V)
    (u : Fin 6 → V) (hu_mem : ∀ a, u a ∈ U) (hu_inj : Function.Injective u) :
    W60Closes (bInd G u) (fun i => (extNbrs C U (u i)).card) := by
  intro L hL cyc hcyc eL hnd hlen hmem hcap
  let c : SimpleCycle 6 L := ⟨hL, cyc, hcyc⟩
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
  refine hC8 (c2k_of_simpleCycle_2k_list G U (k := 4) (by decide) (by decide : 1 ≤ 6) u hu_mem hu_inj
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



theorem degU (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (u : Fin 6 → V) (hu_inj : Function.Injective u)
    (hUimg : Finset.univ.image u = U) (i : Fin 6) :
    (U.filter (G.Adj (u i))).card + ∑ j, bInd G u i j = 6 := by
  have h1 : U.filter (G.Adj (u i)) = (Finset.univ.filter fun j => G.Adj (u i) (u j)).image u := by
    rw [← hUimg, Finset.filter_image]
  have h2 : ∑ j, bInd G u i j = (Finset.univ.filter fun j => ¬ G.Adj (u i) (u j)).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold bInd; split_ifs <;> simp_all
  rw [h1, Finset.card_image_of_injective _ hu_inj, h2, Finset.card_filter_add_card_filter_not, Finset.card_univ,
    Fintype.card_fin]


/-- **Cells (6, 0), (6, 1) at Δ = 10** (OpenCell form, `t ≤ 1`). -/
theorem cell6 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 10) (U : Finset V) (hU : U.card = 6) (t : ℕ)
    (ht1 : t ≤ 1) (ht : compHalfSum (edgeInducedGraph G C hC.1) U = t)
    (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17) : C.card ≤ 49 := by
  by_contra hgt
  push Not at hgt
  have h3 := avoid_hD G hC8 C hC U t ht (by omega) hsp
  have hD3 : hD t ≤ 3 := by interval_cases t <;> decide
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
  have hs : ∀ i j, bInd G u i j = bInd G u j i := fun i j => by
    unfold bInd; simp only [G.adj_comm]
  have hd : ∀ i, bInd G u i i = 1 := fun i => by unfold bInd; simp
  have hb : ∀ i j, bInd G u i j = 0 ∨ bInd G u i j = 1 := fun i j => by
    unfold bInd; split_ifs <;> simp
  have q : ∀ i j, bInd G u i j ≤ 1 := fun i j => (hb i j).elim (fun h => h ▸ Nat.zero_le 1) (fun h => h.le)
  have E0 := degU G U u hu_inj hUimg 0
  rw [Fin.sum_univ_six, hd 0] at E0
  have N0 := hN (u 0)
  have E1 := degU G U u hu_inj hUimg 1
  rw [Fin.sum_univ_six, hs 1 0, hd 1] at E1
  have N1 := hN (u 1)
  have E2 := degU G U u hu_inj hUimg 2
  rw [Fin.sum_univ_six, hs 2 0, hs 2 1, hd 2] at E2
  have N2 := hN (u 2)
  have E3 := degU G U u hu_inj hUimg 3
  rw [Fin.sum_univ_six, hs 3 0, hs 3 1, hs 3 2, hd 3] at E3
  have N3 := hN (u 3)
  have E4 := degU G U u hu_inj hUimg 4
  rw [Fin.sum_univ_six, hs 4 0, hs 4 1, hs 4 2, hs 4 3, hd 4] at E4
  have N4 := hN (u 4)
  have E5 := degU G U u hu_inj hUimg 5
  rw [Fin.sum_univ_six, hs 5 0, hs 5 1, hs 5 2, hs 5 3, hs 5 4, hd 5] at E5
  have N5 := hN (u 5)
  refine w6_ (n := fun i => (extNbrs C U (u i)).card) ⟨w60Closes_of_graph G hC8 C hC U u hu_mem hu_inj,
    k4cl_of G hC8 C hC hdeg U u, hb, hs, (q 0 1), (q 0 2), (q 0 3), (q 0 4), (q 0 5), (q 1 2), (q 1 3), (q 1 4), (q 1 5), (q 2 3), (q 2 4), (q 2 5), (q 3 4), (q 3 5), (q 4 5), ?_,
    (by clear * - E0 N0; beta_reduce; omega), (by clear * - E1 N1; beta_reduce; omega), (by clear * - E2 N2; beta_reduce; omega), (by clear * - E3 N3; beta_reduce; omega), (by clear * - E4 N4; beta_reduce; omega), (by clear * - E5 N5; beta_reduce; omega),
    (hanti (by decide : (0 : Fin 6) ≤ 1)), (hanti (by decide : (1 : Fin 6) ≤ 2)), (hanti (by decide : (2 : Fin 6) ≤ 3)), (hanti (by decide : (3 : Fin 6) ≤ 4)), (hanti (by decide : (4 : Fin 6) ≤ 5))⟩
  beta_reduce
  clear * - hgt hA h3 hD3 hI h2E hsE E0 E1 E2 E3 E4 E5
  omega

end K4D10X
end
