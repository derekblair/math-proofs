module

public import K4D11.W70Abs
public import KGLow.Staircase_Expand
public import KGLow.Step5Bipartite_Sharp
public import KGLow.No3T_Accounting
public import Mathlib.Tactic.ClearExcept
public import Mathlib.Algebra.BigOperators.Fin

/-!
  `K4D11.W70Graph`: **cell `(|U|, T) = (7, 0)` at `Δ = 11`** (`PROOF_K4D11.md` §3): the bridge
  from a `C₈`-free graph with a strong clique `|C| ≥ 57` to the abstract Lemma W70 (`w70_abs`):
  sorting `U` by `n_x = |extNbrs|`, non-edge indicators `bInd`, the per-vertex identities
  `n_x + d_U(x) + e_x = 11`, the master inequality `no3T_master_ineq` (`baseZ 4 11 0 0 = 2`), and
  `W70Closes` from `c2k_of_simpleCycle_2k_list` + the sharp common-neighbour lemma.
  Native, Neon review pending.
-/

namespace K4D11

open SimpleGraph KGen KGLow

-- keep lint logs (which embed the absolute source path) out of the .olean, so cold replay is byte-identical
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

@[expose] public section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Non-edge indicator of `G` on an enumeration `u : Fin 7 → V`. -/
def bInd (G : SimpleGraph V) [DecidableRel G.Adj] (u : Fin 7 → V) (i j : Fin 7) : ℕ :=
  if G.Adj (u i) (u j) then 0 else 1

omit [Fintype V] [DecidableEq V] in
lemma bInd_eq_one_iff (G : SimpleGraph V) [DecidableRel G.Adj] (u : Fin 7 → V) (i j : Fin 7) :
    bInd G u i j = 1 ↔ ¬ G.Adj (u i) (u j) := by
  unfold bInd; split_ifs with h <;> simp [h]

omit [Fintype V] [DecidableEq V] in
lemma edgeWeight_eq_one_add (G : SimpleGraph V) [DecidableRel G.Adj] (u : Fin 7 → V) (a b : Fin 7) :
    edgeWeight G u a b = 1 + bInd G u a b := by
  unfold edgeWeight bInd; split_ifs <;> rfl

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

/-- `complDeg + 1 = Σ_j bInd i j` (the diagonal term is `1`). -/
lemma cd_eq (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (u : Fin 7 → V)
    (hu_mem : ∀ a, u a ∈ U) (hu_inj : Function.Injective u) (hUimg : Finset.univ.image u = U)
    (i : Fin 7) : complDeg G U (u i) + 1 = ∑ j, bInd G u i j := by
  have hb : ∀ j, bInd G u i j = if ¬ G.Adj (u i) (u j) then 1 else 0 := fun j => by
    unfold bInd; split_ifs <;> simp_all
  rw [Finset.sum_congr rfl (fun j _ => hb j), Finset.sum_boole]
  simp only [Nat.cast_id]
  have hins : Finset.univ.filter (fun j => ¬ G.Adj (u i) (u j)) =
      insert i (Finset.univ.filter (fun j => j ≠ i ∧ ¬ G.Adj (u i) (u j))) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h; by_cases hj : j = i
      · exact Or.inl hj
      · exact Or.inr ⟨hj, h⟩
    · rintro (rfl | ⟨_, h⟩)
      · exact G.irrefl
      · exact h
  rw [hins, Finset.card_insert_of_notMem (by simp)]
  congr 1
  unfold complDeg
  rw [← Finset.card_image_of_injective _ hu_inj]
  congr 1
  ext y
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨hyi, hyU⟩, hna⟩
    rw [← hUimg] at hyU
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyU
    exact ⟨j, ⟨fun h => hyi (h ▸ rfl), hna⟩, rfl⟩
  · rintro ⟨j, ⟨hji, hna⟩, rfl⟩
    exact ⟨⟨fun h => hji (hu_inj h), hu_mem j⟩, hna⟩

/-- **Cell (7, 0) at `Δ = 11`.** -/
theorem w70_refute (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ 11)
    (hU : U.card = 7) (hT : compHalfSum (edgeInducedGraph G C hC.1) U = 0)
    (hC_low : 57 ≤ C.card) : False := by
  have hmstr := no3T_master_ineq G (k := 4) (Δ := 11) (by decide) (by decide) C hC U hdeg
    (d := 0) (by decide) (by omega) (by omega) 0 (by omega)
  have hbz : baseZ ((4 : ℕ) : ℤ) ((11 : ℕ) : ℤ) ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) = 2 := by
    unfold baseZ; norm_num
  rw [hbz, ← Nat.cast_sum] at hmstr
  have hF := two_mul_complEdges_eq_sum_complDeg G U
  have hA : ∀ x ∈ U, (extNbrs C U x).card + (degInU G U x + slackE G C U 11 x) = 11 := fun x hx =>
    card_extNbrs_add_scoreF_eq G C hC.1 U 11 (hdeg x hx)
  have hB : ∀ x ∈ U, degInU G U x + complDeg G U x = 6 := fun x hx => by
    have := degInU_add_complDeg_eq G U hx; rw [hU] at this; exact this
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
  rw [hsum] at hF hmstr
  rw [Fin.sum_univ_seven] at hF hmstr
  have hs : ∀ i j, bInd G u i j = bInd G u j i := fun i j => by
    unfold bInd; simp only [G.adj_comm]
  have hd : ∀ i, bInd G u i i = 1 := fun i => by unfold bInd; simp
  have hb : ∀ i j, bInd G u i j = 0 ∨ bInd G u i j = 1 := fun i j => by
    unfold bInd; split_ifs <;> simp
  have E0 := cd_eq G U u hu_mem hu_inj hUimg 0
  rw [Fin.sum_univ_seven, hd 0] at E0
  have A0 := hA (u 0) (hu_mem 0)
  have B0 := hB (u 0) (hu_mem 0)
  have E1 := cd_eq G U u hu_mem hu_inj hUimg 1
  rw [Fin.sum_univ_seven, hs 1 0, hd 1] at E1
  have A1 := hA (u 1) (hu_mem 1)
  have B1 := hB (u 1) (hu_mem 1)
  have E2 := cd_eq G U u hu_mem hu_inj hUimg 2
  rw [Fin.sum_univ_seven, hs 2 0, hs 2 1, hd 2] at E2
  have A2 := hA (u 2) (hu_mem 2)
  have B2 := hB (u 2) (hu_mem 2)
  have E3 := cd_eq G U u hu_mem hu_inj hUimg 3
  rw [Fin.sum_univ_seven, hs 3 0, hs 3 1, hs 3 2, hd 3] at E3
  have A3 := hA (u 3) (hu_mem 3)
  have B3 := hB (u 3) (hu_mem 3)
  have E4 := cd_eq G U u hu_mem hu_inj hUimg 4
  rw [Fin.sum_univ_seven, hs 4 0, hs 4 1, hs 4 2, hs 4 3, hd 4] at E4
  have A4 := hA (u 4) (hu_mem 4)
  have B4 := hB (u 4) (hu_mem 4)
  have E5 := cd_eq G U u hu_mem hu_inj hUimg 5
  rw [Fin.sum_univ_seven, hs 5 0, hs 5 1, hs 5 2, hs 5 3, hs 5 4, hd 5] at E5
  have A5 := hA (u 5) (hu_mem 5)
  have B5 := hB (u 5) (hu_mem 5)
  have E6 := cd_eq G U u hu_mem hu_inj hUimg 6
  rw [Fin.sum_univ_seven, hs 6 0, hs 6 1, hs 6 2, hs 6 3, hs 6 4, hs 6 5, hd 6] at E6
  have A6 := hA (u 6) (hu_mem 6)
  have B6 := hB (u 6) (hu_mem 6)
  refine w70_abs (n := fun i => nf (u i)) (w70Closes_of_graph G hC8 C hC U u hu_mem hu_inj) hb hs hanti
    ?_ (by clear * - A0 B0 E0; beta_reduce; try simp only [nf] at *; omega) (by clear * - A1 B1 E1; beta_reduce; try simp only [nf] at *; omega) (by clear * - A2 B2 E2; beta_reduce; try simp only [nf] at *; omega) (by clear * - A3 B3 E3; beta_reduce; try simp only [nf] at *; omega) (by clear * - A4 B4 E4; beta_reduce; try simp only [nf] at *; omega) (by clear * - A5 B5 E5; beta_reduce; try simp only [nf] at *; omega) (by clear * - A6 B6 E6; beta_reduce; try simp only [nf] at *; omega)
  beta_reduce
  clear * - hmstr hF A0 A1 A2 A3 A4 A5 A6 B0 B1 B2 B3 B4 B5 B6 E0 E1 E2 E3 E4 E5 E6
  try simp only [nf] at *
  omega

end
end K4D11
