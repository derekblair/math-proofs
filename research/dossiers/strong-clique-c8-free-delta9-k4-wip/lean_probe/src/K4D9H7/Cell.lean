module

public import K4D9F.MainC
public import K4D9H7.Chk
public import K4D9H7.D.L7
public import K4D9Q.Sound
import K4D9H7.Lv
import K4D9H7.TAll
public import K4D9A.Close
public import K4D10W.Gen
public import KGLow.Staircase_Expand
public import KGLow.Step5Bipartite_Sharp

/-!
K4D9H7.Cell — **cell (7,0) at Δ = 9** (Architecture B, DESIGN_REST_NEON §6.4; native, Neon review pending).
Enumerate `U` by `u`, classify the non-edge graph of `G[U]` (`K4D9H7.lv7`: isomorphic to a class `L7[j]` via `σ`),
re-index `u' = u ∘ σ` so that `bI G u' = bF L7[j]`, derive `n_i ≤ capV` (Δ = 9, `K4D9A.nW_cap`) and
`22 + |F| ≤ Σ n` (|C| ≥ 43, |C| ≤ e(G[U]) + Σ n, T = 0), and close by `W70Closes` (C8-freeness), `K4D9A.cl9a_of`
and the checked tree of `L7[j]` (`K4D9H7.tall`, `abs_of_chk`).
-/

@[expose] public section
namespace K4D9H7
open SimpleGraph KGen KGLow K4D10M K4D10G.Cell43 K4D10F K4D9A K4D9Q K4D10W

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
lemma edgeWeight_eq_one_add_bI (G : SimpleGraph V) [DecidableRel G.Adj] (u : Fin 7 → V) (a b : Fin 7) :
    KGLow.edgeWeight G u a b = 1 + bI G u a b := by
  unfold KGLow.edgeWeight bI; split_ifs <;> rfl

omit [Fintype V] in
lemma bI_eq_one_iff (G : SimpleGraph V) [DecidableRel G.Adj] (u : Fin 7 → V) (i j : Fin 7) :
    bI G u i j = 1 ↔ ¬ G.Adj (u i) (u j) := by
  unfold bI; split_ifs with h <;> simp [h]

/-- `W70Closes` from `C₈`-freeness (copy of `K4D10W.w70Closes_of_graph` for `bI`). -/
theorem w70_bI (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C) (U : Finset V)
    (u : Fin 7 → V) (hu_mem : ∀ a, u a ∈ U) (hu_inj : Function.Injective u) :
    W70Closes (bI G u) (fun i => (extNbrs C U (u i)).card) := by
  intro L hL cyc hcyc eL hnd hlen hmem hcap
  let c : SimpleCycle 7 L := ⟨hL, cyc, hcyc⟩
  have hbsum : ∀ i : Fin L, bI G u (cyc i) (cyc (succMod L (by omega) i)) =
      if i ∈ eL.toFinset then 1 else 0 := by
    intro i
    simp only [List.mem_toFinset]
    by_cases h : i ∈ eL
    · rw [if_pos h]; exact (hmem i).1 h
    · rw [if_neg h]
      have h' := (hmem i).not.1 h
      unfold bI at h' ⊢; split_ifs at h' ⊢ <;> simp_all
  have hwt : cycWt (edgeWeight G u) c = 2 * 4 := by
    unfold cycWt
    simp only [edgeWeight_eq_one_add_bI, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    have h2 : ∑ i : Fin L, bI G u (c.f i) (c.f (succMod L (Nat.lt_of_lt_of_le (by decide) c.hL) i)) =
        eL.length := by
      rw [Finset.sum_congr rfl (fun i _ => hbsum i), Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.univ_inter, List.toFinset_card_of_nodup hnd]
      simp
    rw [h2]; omega
  refine hC8 (c2k_of_simpleCycle_2k_list G U (k := 4) (by decide) (by decide : 1 ≤ 7) u hu_mem hu_inj
    c hwt eL hnd (fun i => (hmem i).trans (bI_eq_one_iff G u _ _)) ?_)
  intro t ht
  obtain ⟨hx3, hy3⟩ := hcap t ht
  dsimp only at hx3 hy3
  have hne : u (cyc eL[t]) ≠ u (cyc (succMod L (by omega) eL[t])) := fun h =>
    succMod_ne (by omega) eL[t] (hcyc (hu_inj h)).symm
  have hnadj : ¬ G.Adj (u (cyc eL[t])) (u (cyc (succMod L (by omega) eL[t]))) :=
    (bI_eq_one_iff G u _ _).1 ((hmem _).1 (List.getElem_mem ht))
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

theorem degU_bI (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (u : Fin 7 → V) (hu_inj : Function.Injective u)
    (hUimg : Finset.univ.image u = U) (i : Fin 7) :
    (U.filter (G.Adj (u i))).card + ∑ j, bI G u i j = 7 := by
  have h1 : U.filter (G.Adj (u i)) = (Finset.univ.filter fun j => G.Adj (u i) (u j)).image u := by
    rw [← hUimg, Finset.filter_image]
  have h2 : ∑ j, bI G u i j = (Finset.univ.filter fun j => ¬ G.Adj (u i) (u j)).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold bI; split_ifs <;> simp_all
  rw [h1, Finset.card_image_of_injective _ hu_inj, h2, Finset.card_filter_add_card_filter_not, Finset.card_univ,
    Fintype.card_fin]

theorem cnt_le (f : Nat → Bool) : ∀ n, cnt f n ≤ n
  | 0 => Nat.le_refl _
  | n + 1 => by
    have := cnt_le f n
    show sumR (fun a => if f a then 1 else 0) n + (if f n then 1 else 0) ≤ n + 1
    unfold cnt at this; split_ifs <;> omega

theorem ec_le (h : Nat → Nat → Bool) : ∀ n, n ≤ 7 → ec h n ≤ 7 * n
  | 0, _ => Nat.le_refl _
  | n + 1, hn => by
    have := ec_le h n (by omega)
    have := cnt_le (fun a => h a n) n
    show ec h n + cnt (fun a => h a n) n ≤ 7 * (n + 1)
    omega

theorem no_bij8 (φ : Nat → Nat) (h : Good.Bij' φ 8 7) : False := by
  have := Finset.card_le_card_of_injOn φ (s := Finset.range 8) (t := Finset.range 7)
    (fun i hi => Finset.mem_range.2 (h.1 i (Finset.mem_range.1 hi)))
    (fun i hi j hj e => h.2 i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) e)
  simp at this

/-- classification: any enumeration of a 7-set can be re-indexed so that its non-edge indicator is a class of L7 -/
theorem classify (G : SimpleGraph V) [DecidableRel G.Adj] (u : Fin 7 → V) (hu : Function.Injective u) :
    ∃ j < K4D9H7.D.L7.length, ∃ σ : Fin 7 → Fin 7, Function.Injective σ ∧
      bI G (u ∘ σ) = bF (K4D9H7.D.L7.getD j []) := by
  let h : Nat → Nat → Bool := fun a b =>
    if hab : a < 7 ∧ b < 7 then (a != b) && !(decide (G.Adj (u ⟨a, hab.1⟩) (u ⟨b, hab.2⟩))) else false
  have hs : Sym h 7 := by
    intro a ha b hb
    by_cases e : a = b
    · subst e; rfl
    · have e1 : (a != b) = true := bne_iff_ne.2 e
      have e2 : (b != a) = true := bne_iff_ne.2 (Ne.symm e)
      simp only [h, dif_pos (And.intro ha hb), dif_pos (And.intro hb ha), e1, e2, G.adj_comm]
  have hi : Irr h 7 := by
    intro a ha; simp [h, ha]
  rcases lv7 h hs hi (Nat.zero_le _) ((ec_le h 7 le_rfl).trans (by norm_num)) with
    ⟨c, hc, -⟩ | ⟨φ, hφ, -⟩ | ⟨hd, -⟩ | ⟨j, hj, σ, hσ, hiso⟩
  · simp [K4D9H7.D.NC] at hc
  · exact (no_bij8 φ hφ).elim
  · exact absurd hd (by decide)
  · refine ⟨j, hj, fun a => ⟨σ a, hσ.1 a a.2⟩, fun a b e => Fin.ext (hσ.2 a a.2 b b.2 (congrArg Fin.val e)), ?_⟩
    funext a b
    have hab := hiso a a.2 b b.2
    simp only [h, dif_pos (And.intro (hσ.1 a a.2) (hσ.1 b b.2))] at hab
    unfold bI bF
    by_cases e : a = b
    · subst e; simp
    · have e' : σ a ≠ σ b := fun x => e (Fin.ext (hσ.2 a a.2 b b.2 x))
      simp only [Function.comp_apply, e, if_false]
      rw [hab]
      by_cases hG : G.Adj (u ⟨σ a, hσ.1 a a.2⟩) (u ⟨σ b, hσ.1 b b.2⟩) <;> simp [hG, e']

end K4D9H7

namespace K4D9F
open SimpleGraph KGen KGLow K4D10M K4D10G.Cell43 K4D10F K4D9A K4D10W K4D9H7

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **cell (7,0) at Δ = 9** -/
theorem openCell9_70 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9) : OpenCell9 G C hC 7 0 := by
  intro U hU ht hsp _
  by_contra hgt
  push Not at hgt
  have h3 := avoid_hD G hC8 C hC U 0 ht (by norm_num) hsp
  have hD0 : K4D10F.hD 0 = 0 := by decide
  rw [hD0] at h3
  have hA := acct3W C U
  have hI := inK_le_inducedW G C hC.1 U
  have h2E := two_le_sum G U
  have hsE := Finset.sum_le_sum (s := U) fun x _ => edgesAt_le G U x
  -- an enumeration of U
  let LU : List V := U.toList
  have hL_nd : LU.Nodup := U.nodup_toList
  have hL_len : LU.length = 7 := by rw [Finset.length_toList, hU]
  let u0 : Fin 7 → V := fun i => LU[i.1]'(by omega)
  have hu0_inj : Function.Injective u0 := fun a b h => Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp h)
  obtain ⟨j, hj, σ, hσ, hb⟩ := classify G u0 hu0_inj
  set g := K4D9H7.D.L7.getD j [] with hg
  let u : Fin 7 → V := u0 ∘ σ
  have hu_inj : Function.Injective u := hu0_inj.comp hσ
  have hu_mem : ∀ a, u a ∈ U := fun a => Finset.mem_toList.mp (List.getElem_mem _)
  have hUimg : Finset.univ.image u = U := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx; exact hu_mem a
    · rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin, hU]
  have hsum : ∀ f : V → ℕ, ∑ x ∈ U, f x = ∑ i : Fin 7, f (u i) := fun f => by
    rw [← hUimg, Finset.sum_image (fun a _ b _ h => hu_inj h)]
  have hb' : bI G u = bF g := hb
  -- the closers for the re-indexed enumeration
  have huW : ∀ i, u i ∉ Finset.univ \ U := fun i h => (Finset.mem_sdiff.1 h).2 (hu_mem i)
  have hX : ∀ i, ∀ w ∈ extNbrs C U (u i), (edgeInducedGraph G C hC.1).Adj (u i) w ∧ w ∈ Finset.univ \ U :=
    fun i w hw => ⟨(Finset.mem_filter.1 hw).2.2, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hw).2.1⟩⟩
  have hN := nW_cap G hdeg (Finset.univ \ U) u hu_inj huW
  have hA9 := cl9a_of G (edgeInducedGraph G C hC.1) (sc_of G C hC) (free_of G hC8) (Finset.univ \ U) u hu_inj huW
    (fun i => extNbrs C U (u i)) hX hN
  have hW := w70_bI G hC8 C hC U u hu_mem hu_inj
  rw [hb'] at hA9 hW hN
  have hcap : ∀ i, (extNbrs C U (u i)).card ≤ capV (bF g) i := fun i =>
    (Finset.card_le_card fun w hw => Finset.mem_filter.2 ⟨(hX i w hw).2,
      G.mem_edgeSet.1 (hC.1 _ (Finset.mem_filter.1 hw).2.2)⟩).trans (hN i)
  obtain ⟨t, htc⟩ := tall j hj
  refine abs_of_chk (fun i => (extNbrs C U (u i)).card) g t htc hW hA9 hcap ?_
  -- 22 + |F| ≤ Σ n
  rw [hsum] at hA h2E hsE
  rw [Fin.sum_univ_seven] at hA h2E hsE
  rw [hsum, Fin.sum_univ_seven] at hsE
  have hs : ∀ i j, bI G u i j = bI G u j i := fun i j => by unfold bI; simp only [G.adj_comm]
  have hd : ∀ i, bI G u i i = 1 := fun i => by unfold bI; simp
  have E0 := degU_bI G U u hu_inj hUimg 0
  rw [Fin.sum_univ_seven, hd 0] at E0
  have E1 := degU_bI G U u hu_inj hUimg 1
  rw [Fin.sum_univ_seven, hs 1 0, hd 1] at E1
  have E2 := degU_bI G U u hu_inj hUimg 2
  rw [Fin.sum_univ_seven, hs 2 0, hs 2 1, hd 2] at E2
  have E3 := degU_bI G U u hu_inj hUimg 3
  rw [Fin.sum_univ_seven, hs 3 0, hs 3 1, hs 3 2, hd 3] at E3
  have E4 := degU_bI G U u hu_inj hUimg 4
  rw [Fin.sum_univ_seven, hs 4 0, hs 4 1, hs 4 2, hs 4 3, hd 4] at E4
  have E5 := degU_bI G U u hu_inj hUimg 5
  rw [Fin.sum_univ_seven, hs 5 0, hs 5 1, hs 5 2, hs 5 3, hs 5 4, hd 5] at E5
  have E6 := degU_bI G U u hu_inj hUimg 6
  rw [Fin.sum_univ_seven, hs 6 0, hs 6 1, hs 6 2, hs 6 3, hs 6 4, hs 6 5, hd 6] at E6
  unfold needF sn
  rw [← hb']
  beta_reduce
  clear * - hgt hA h3 hI h2E hsE E0 E1 E2 E3 E4 E5 E6
  omega

end K4D9F
end
