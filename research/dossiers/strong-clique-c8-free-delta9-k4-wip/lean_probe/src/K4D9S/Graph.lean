module

public import K4D9S.T1060
public import K4D9S.Cap
public import K4D9X.Graph

/-!
  `K4D9S.Graph`: **cell (6,1) at Δ = 9, band E ≤ 1** (E = number of C-edges avoiding U; w61d9/s61.py + gen61.py;
  native, Neon review pending). As `K4D9X.cell60_9`, with Σ n ≥ 27 + |F| (|C| ≥ 43, E ≤ 1) and the generated tree `w6_`
  closed by `W60Closes` (sharp lemma) and Lemma K4PCap (`K4C4`, `K4C3` from `K4D9S.Cap.k4pN/k3pN`, pigeonhole inside
  N(v) \ U, |N(v) \ U| ≤ 9 − |N(v) ∩ U| = 3 + Σ_j b v j).
-/

@[expose] public section
namespace K4D9S
open SimpleGraph KGen KGLow K4D10M K4D10G.Cell43 K4D10F K4D10W

variable {V : Type*} [Fintype V] [DecidableEq V]

section
variable (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
  (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9) (U : Finset V) (u : Fin 6 → V)
  (hu_mem : ∀ i, u i ∈ U) (hu_inj : Function.Injective u) (hUimg : Finset.univ.image u = U)

include hC8 hC hu_mem hu_inj in
/-- sharp lemma at a non-edge: `r + 2 ≤ n_i, n_j` ⇒ `r ≤ |(N(u i) ∩ N(u j)) \ U|`. -/
theorem xs_ge (i j : Fin 6) (hij : i ≠ j) (hb : K4D9X.bInd G u i j = 1) (r : ℕ)
    (h1 : r + 2 ≤ (extNbrs C U (u i)).card) (h2 : r + 2 ≤ (extNbrs C U (u j)).card) :
    r ≤ ((G.neighborFinset (u i) ∩ G.neighborFinset (u j)) \ U).card := by
  have hsh := common_neighbors_ge_of_nonadj_sharp (by decide : 3 ≤ 4) hC8 hC (hu_mem i) (hu_mem j)
    (fun h => hij (hu_inj h)) (K4D9X.bInd_one.1 hb)
    (A_x := extNbrs C U (u i)) (A_y := extNbrs C U (u j))
    (Finset.disjoint_left.mpr fun a ha => (Finset.mem_filter.mp ha).2.1)
    (Finset.disjoint_left.mpr fun a ha => (Finset.mem_filter.mp ha).2.1)
    (fun a ha => (Finset.mem_filter.mp ha).2.2) (fun a ha => (Finset.mem_filter.mp ha).2.2)
  have := le_min h1 h2
  omega

include hdeg hu_inj hUimg in
/-- `|N(u v) \ U| ≤ 3 + Σ_j b v j`. -/
theorem no_le (v : Fin 6) :
    (G.neighborFinset (u v) \ U).card ≤ 3 + (K4D9X.bInd G u v 0 + K4D9X.bInd G u v 1 + K4D9X.bInd G u v 2 + K4D9X.bInd G u v 3 +
      K4D9X.bInd G u v 4 + K4D9X.bInd G u v 5) := by
  have E := K4D9X.degU G U u hu_inj hUimg v
  rw [Fin.sum_univ_six] at E
  have hdis : Disjoint (G.neighborFinset (u v) \ U) (U.filter (G.Adj (u v))) :=
    Finset.disjoint_left.2 fun w h1 h2 => (Finset.mem_sdiff.1 h1).2 (Finset.mem_filter.1 h2).1
  have e := Finset.card_union_add_card_inter (G.neighborFinset (u v) \ U) (U.filter (G.Adj (u v)))
  rw [Finset.disjoint_iff_inter_eq_empty.1 hdis, Finset.card_empty] at e
  have hs : (G.neighborFinset (u v) \ U) ∪ U.filter (G.Adj (u v)) ⊆ G.neighborFinset (u v) := fun w hw => by
    rcases Finset.mem_union.1 hw with h | h
    · exact (Finset.mem_sdiff.1 h).1
    · exact (G.mem_neighborFinset _ w).2 (Finset.mem_filter.1 h).2
  have := Finset.card_le_card hs
  rw [G.card_neighborFinset_eq_degree] at this
  have := hdeg (u v)
  omega

include hC8 hC hdeg hu_mem hu_inj hUimg in
theorem k4c_of : K4C4 (K4D9X.bInd G u) (fun i => (extNbrs C U (u i)).card) := by
  intro k0 k1 k2 k3 v hnd e01 e02 e03 e12 e13 e23 f0 f1 f2 f3 r0 r1 r2 r3 a0 a1 a2 a3 c0 c1 c2 c3 t0 t1 t2 t3 hs
  beta_reduce at *
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, List.mem_nil_iff, not_false_eq_true] at hnd
  obtain ⟨⟨n01, n02, n03, n0v⟩, ⟨n12, n13, n1v⟩, ⟨n23, n2v⟩, n3v⟩ := hnd
  have A : ∀ {i j}, K4D9X.bInd G u i j = 0 → G.Adj (u i) (u j) := fun h => K4D9X.bInd_zero.1 h
  have Nn : ∀ {i j}, K4D9X.bInd G u i j = 1 → ¬ G.Adj (u i) (u j) := fun h => K4D9X.bInd_one.1 h
  have x0 := xs_ge G hC8 C hC U u hu_mem hu_inj v k0 (Ne.symm n0v) f0 r0 c0 a0
  have x1 := xs_ge G hC8 C hC U u hu_mem hu_inj v k1 (Ne.symm n1v) f1 r1 c1 a1
  have x2 := xs_ge G hC8 C hC U u hu_mem hu_inj v k2 (Ne.symm n2v) f2 r2 c2 a2
  have x3 := xs_ge G hC8 C hC U u hu_mem hu_inj v k3 (Ne.symm n3v) f3 r3 c3 a3
  have hno := no_le G hdeg U u hu_inj hUimg v
  let k : Fin 4 → V := ![u k0, u k1, u k2, u k3]
  let R : Fin 4 → Finset V := fun i => (G.neighborFinset (u v) ∩ G.neighborFinset (k i)) \ U
  refine free_of G hC8 (k4pN G k ?_ (u v) ?_ (G.neighborFinset (u v) \ U) (fun r hr => (G.mem_neighborFinset _ _).1
    (Finset.mem_sdiff.1 hr).1) R (fun i r hr => ?_) (fun i => ?_) ?_)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [k] at hij ⊢ <;> first | exact A e01 | exact (A e01).symm | exact A e02 | exact (A e02).symm | exact A e03 | exact (A e03).symm | exact A e12 | exact (A e12).symm | exact A e13 | exact (A e13).symm | exact A e23 | exact (A e23).symm
  · intro i
    fin_cases i <;> simp [k] <;> first | exact Nn f0 | exact Nn f1 | exact Nn f2 | exact Nn f3
  · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hr
    obtain ⟨h3, h4⟩ := Finset.mem_inter.1 h1
    exact ⟨(G.mem_neighborFinset _ _).1 h4, Finset.mem_sdiff.2 ⟨h3, h2⟩⟩
  · fin_cases i
    · exact le_trans t0 x0
    · exact le_trans t1 x1
    · exact le_trans t2 x2
    · exact le_trans t3 x3
  · rw [Fin.sum_univ_four]
    have y0 : r0 ≤ (R 0).card := x0
    have y1 : r1 ≤ (R 1).card := x1
    have y2 : r2 ≤ (R 2).card := x2
    have y3 : r3 ≤ (R 3).card := x3
    omega

include hC8 hC hdeg hu_mem hu_inj hUimg in
theorem k3c_of : K4C3 (K4D9X.bInd G u) (fun i => (extNbrs C U (u i)).card) := by
  intro k0 x y z v hnd e0x e0y e0z exy exz eyz fx fy fz rx ry rz ax ay az cx cy cz tx ty tz hs
  beta_reduce at *
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, List.mem_nil_iff, not_false_eq_true] at hnd
  obtain ⟨⟨n0x, n0y, n0z, n0v⟩, ⟨nxy, nxz, nxv⟩, ⟨nyz, nyv⟩, nzv⟩ := hnd
  have A : ∀ {i j}, K4D9X.bInd G u i j = 0 → G.Adj (u i) (u j) := fun h => K4D9X.bInd_zero.1 h
  have Nn : ∀ {i j}, K4D9X.bInd G u i j = 1 → ¬ G.Adj (u i) (u j) := fun h => K4D9X.bInd_one.1 h
  have I : ∀ {i j : Fin 6}, i ≠ j → u i ≠ u j := fun h e => h (hu_inj e)
  have xx := xs_ge G hC8 C hC U u hu_mem hu_inj v x (Ne.symm nxv) fx rx cx ax
  have xy := xs_ge G hC8 C hC U u hu_mem hu_inj v y (Ne.symm nyv) fy ry cy ay
  have xz := xs_ge G hC8 C hC U u hu_mem hu_inj v z (Ne.symm nzv) fz rz cz az
  have hno := no_le G hdeg U u hu_inj hUimg v
  have mem : ∀ t : Fin 6, ∀ r ∈ (G.neighborFinset (u v) ∩ G.neighborFinset (u t)) \ U,
      G.Adj (u t) r ∧ r ∈ G.neighborFinset (u v) \ U := fun t r hr => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hr
    obtain ⟨h3, h4⟩ := Finset.mem_inter.1 h1
    exact ⟨(G.mem_neighborFinset _ _).1 h4, Finset.mem_sdiff.2 ⟨h3, h2⟩⟩
  refine free_of G hC8 (k3pN G (u k0) (u x) (u y) (u z) (u v) (A e0x) (A e0y) (A e0z) (I nxy) (I nxz) (I nyz)
    (I (Ne.symm n0v)) (I (Ne.symm nxv)) (I (Ne.symm nyv)) (I (Ne.symm nzv)) (Nn fx) (Nn fy) (Nn fz)
    (G.neighborFinset (u v) \ U) (fun r hr => (G.mem_neighborFinset _ _).1 (Finset.mem_sdiff.1 hr).1)
    (fun h => (Finset.mem_sdiff.1 h).2 (hu_mem k0)) _ _ _ (mem x) (mem y) (mem z) (by omega) (by omega) (by omega)
    (by omega))
end

/-- **Cell (6,1) at Δ = 9, band E ≤ 1.** -/
theorem cell61_le1 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9) (U : Finset V) (hU : U.card = 6)
    (hE : (C.filter fun e => ∀ v ∈ e, v ∉ U).card ≤ 1) : C.card ≤ 42 := by
  by_contra hgt
  push Not at hgt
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
  refine w6_ (n := fun i => (extNbrs C U (u i)).card) ⟨K4D9X.w60Closes_of_graph G hC8 C hC U u hu_mem hu_inj,
    k4c_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg, k3c_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg,
    hb, hs, hd, (q 0 1), (q 0 2), (q 0 3), (q 0 4), (q 0 5), (q 1 2), (q 1 3), (q 1 4), (q 1 5), (q 2 3), (q 2 4), (q 2 5), (q 3 4), (q 3 5), (q 4 5), ?_,
    (by clear * - E0 N0; beta_reduce; omega), (by clear * - E1 N1; beta_reduce; omega), (by clear * - E2 N2; beta_reduce; omega), (by clear * - E3 N3; beta_reduce; omega), (by clear * - E4 N4; beta_reduce; omega), (by clear * - E5 N5; beta_reduce; omega),
    (hanti (by decide : (0 : Fin 6) ≤ 1)), (hanti (by decide : (1 : Fin 6) ≤ 2)), (hanti (by decide : (2 : Fin 6) ≤ 3)), (hanti (by decide : (3 : Fin 6) ≤ 4)), (hanti (by decide : (4 : Fin 6) ≤ 5))⟩
  beta_reduce
  clear * - hgt hA hE hI h2E hsE E0 E1 E2 E3 E4 E5
  omega

end K4D9S
end
