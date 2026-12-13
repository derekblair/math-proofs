import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.Basic
import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.NormalizeT2_A
import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.NormalizeT2_B

/-!
# Mixed hubs at order 41: Step 4b (`b₃ = 0, t = 2`)

Assuming `no_t0`, `no_a2`, and Step 4a (`no_b3_eq_1_t2`), no W-root `x` has `surplus G x 3 = 0`
and `t(x) = 2` (`Hyp.no_b3_eq_0_t2`).
* Normalizing `(bh, u, lk) ↦ (1, 14, 18)` puts `h` in branch `1` rim, `k = f 18`, and `(14, 18) ∈ hor`.
* Since `f 2 ∈ W` sees `k` and not `h` (`no_both_see_rim_tree`), `t(f 2) = 2`; combined with
  Step 2 (`no_b3_eq_2_of_wedge`) and Step 4a (`no_b3_eq_1_t2`), this forces `surplus G (f 2) 3 = 0`.
* Hence branch `2` has no folds, no second edge `(u', 18)` (`no_second_edge_to_l3_of_b3_zero`),
  and no internal L3 edge; branch `1` has no internal L3 edge, no edge `(u', 18)` (`C₈`), and `≤ 1`
  fold (`no_b3_eq_2_of_wedge`); branch `3` has `≤ 2` intersecting folds (`no_disjoint_folds_tree`).
* This leaves only `(3, 1)` (`NormalizeT2_A`) and `(2, 3)` (`NormalizeT2_B`), both dispatched to
  `CertsT2.refuted_t2`.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub41

open SimpleGraph Finset RootedTree TreeChart
open MixedHub43.Defs MixedHub41.Defs CertsT2 NormalizeT2_A NormalizeT2_B

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def leafBitsOf2 (b off : ℕ) : ℕ :=
  let s := off / 2; let l0 := off % 2
  (s <<< (3 * b)) ||| (l0 <<< (3 * b + 1 + s))

private def normT2Init (bh u lk : ℕ) : ℕ :=
  let b1 := bh - 1; let b2 := (u - 10) / 4
  let p := match b1, b2 with
    | 0, 1 => 0 | 1, 0 => 1 | 0, 2 => 2 | 1, 2 => 3 | 2, 0 => 4 | _, _ => 5
  512 * p + (leafBitsOf2 1 ((u - 10) % 4) ||| leafBitsOf2 2 ((lk - 10) % 4))

private theorem normT2Init_ok : ∀ bh ∈ [1, 2, 3], ∀ u ∈ TreeChart.parents, ∀ lk ∈ TreeChart.parents,
    bh ≠ anc u → bh ≠ anc lk → anc u ≠ anc lk →
    fullAut (normT2Init bh u lk) 1 = bh ∧
    fullAut (normT2Init bh u lk) 2 = anc u ∧
    fullAut (normT2Init bh u lk) 14 = u ∧
    fullAut (normT2Init bh u lk) 18 = lk := by decide +kernel

private theorem allHorT2_41_nodup : allHorT2_41.Nodup := by decide +kernel
private theorem allHorT2_41_len : allHorT2_41.length = 46 := by decide +kernel
private theorem foldsAC_len : foldsAC.length = 8 := by decide +kernel
private theorem foldsA_len : foldsA.length = 4 := by decide +kernel
private theorem foldsC_nodup : foldsC.Nodup := by decide +kernel
private theorem foldsC_len : foldsC.length = 4 := by decide +kernel

private def checkT2Spec (s : T2Spec) : Bool :=
  s.1.Nodup && (s.1.all fun e => 10 ≤ e.1 && e.1 < e.2 && e.2 < 22) &&
  s.2.Nodup && (s.2.all fun e => 10 ≤ e.1 && e.1 < e.2 && e.2 < 22 && anc e.1 == anc e.2) &&
  (22 + s.2.length + (TreeChart.freshSlots [(18, 2)] s.1 s.2).length == 41)

private theorem orbitsT2_check_base : CertsT2_Base.orbits.all checkT2Spec = true := by decide +kernel
private theorem orbitsT2_check_real : CertsT2_Real.orbits.all checkT2Spec = true := by decide +kernel

private theorem orbitsT2_spec {s : T2Spec} (hs : s ∈ orbitsT2) :
    s.1.Nodup ∧ (∀ e ∈ s.1, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22) ∧
    s.2.Nodup ∧ (∀ e ∈ s.2, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 ∧ anc e.1 = anc e.2) ∧
    22 + s.2.length + (TreeChart.freshSlots [(18, 2)] s.1 s.2).length = 41 := by
  have hchk : checkT2Spec s = true := by
    rcases List.mem_append.mp hs with h | h
    · exact List.all_eq_true.mp orbitsT2_check_base s h
    · exact List.all_eq_true.mp orbitsT2_check_real s h
  unfold checkT2Spec at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hchk
  exact ⟨hchk.1.1.1.1, fun e he => let h := hchk.1.1.1.2 e he; ⟨h.1.1, h.1.2, h.2⟩,
    hchk.1.1.2, fun e he => let h := hchk.1.2 e he; ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩, hchk.2⟩

private theorem sublist_idx_lt_t2 {α : Type*} [DecidableEq α] {xs : List α} (hnd : xs.Nodup)
    {a b : α} (hsub : [a, b].Sublist xs) : xs.idxOf a < xs.idxOf b := by
  induction xs with
  | nil => cases hsub
  | cons z zs ih =>
    have ⟨hz, hnd'⟩ := List.nodup_cons.mp hnd
    cases hsub with
    | cons _ h =>
      have ha : a ∈ zs := h.subset (by simp); have hb : b ∈ zs := h.subset (by simp)
      have haz : z ≠ a := fun e => hz (e ▸ ha); have hbz : z ≠ b := fun e => hz (e ▸ hb)
      simp only [List.idxOf_cons_ne _ haz, List.idxOf_cons_ne _ hbz]
      exact Nat.succ_lt_succ (ih hnd' h)
    | cons_cons _ h =>
      have hb : b ∈ zs := h.subset (by simp); have hab : a ≠ b := fun e => hz (e ▸ hb)
      simp only [List.idxOf_cons_self, List.idxOf_cons_ne _ hab]
      exact Nat.zero_lt_succ _

private theorem sublist_foldsAC_of {fs : List (ℕ × ℕ)} (hsub : fs.Sublist validFolds)
    (hnoB : ∀ e ∈ fs, anc e.1 ≠ 2) : fs.Sublist foldsAC := by
  have heq : foldsAC = validFolds.filter fun f => !(14 ≤ f.1 && f.1 < 18) := rfl
  rw [heq]
  have hfilt : fs.filter (fun f => !(14 ≤ f.1 && f.1 < 18)) = fs := by
    rw [List.filter_eq_self]
    intro e he
    have hv := MixedHub43.validFolds_spec (hsub.subset he)
    have hnb := hnoB e he
    have : ∀ u ∈ TreeChart.parents, anc u ≠ 2 → (!(14 ≤ u && u < 18)) = true := by decide
    exact this e.1 (TreeChart.mem_parents_iff.mpr ⟨hv.1, by omega⟩) hnb
  rw [← hfilt]; exact hsub.filter _

private theorem sublist_foldsC_of_ac {fs : List (ℕ × ℕ)} (hsub : fs.Sublist foldsAC)
    (hC : ∀ e ∈ fs, anc e.1 = 3) : fs.Sublist foldsC := by
  have heq : foldsC = foldsAC.filter fun f => 18 ≤ f.1 := by decide
  rw [heq]
  have hfilt : fs.filter (fun f => 18 ≤ f.1) = fs := by
    rw [List.filter_eq_self]; intro e he
    have hv := MixedHub43.validFolds_spec ((by decide : foldsAC.Sublist validFolds).subset (hsub.subset he))
    have hc := hC e he
    have : ∀ u ∈ TreeChart.parents, anc u = 3 → decide (18 ≤ u) = true := by decide
    exact this e.1 (TreeChart.mem_parents_iff.mpr ⟨hv.1, by omega⟩) hc
  rw [← hfilt]; exact hsub.filter _

variable {h k : V}

namespace Hyp

variable (H : Hyp G h k)
include H

/-- **Step 4b (`b₃ = 0, t = 2`).** Assuming `no_t0`, `no_a2`, and Step 4a (`no_b3_t2`), no W-root
has `b₃ = 0` and `t = 2`. -/
theorem no_b3_eq_0_t2
    (no_t0 : ∀ w : V, H.IsW w → 1 ≤ ∑ u ∈ layer G w 3, (G.degree u - 3))
    (no_a2 : ∀ w : V, H.IsW w → horiz G w 2 = 0)
    (no_b3_t2 : ∀ w : V, H.IsW w → surplus G w 3 = 1 → ∑ u ∈ layer G w 3, (G.degree u - 3) = 2 → False)
    {x : V} (hx : H.IsW x)
    (hb3 : surplus G x 3 = 0) (ht2 : ∑ u ∈ layer G x 3, (G.degree u - 3) = 2) : False := by
  have hc := H.conn
  have hid := H.identity hx.1 hx.2
  have ha2 := no_a2 x hx
  obtain ⟨m1, hm1⟩ := even_horiz (G := G) x 1
  have h1 : horiz G x 1 = 0 := by omega
  have b2 : surplus G x 2 = 0 := by omega
  rw [ht2] at hid
  rw [H.excess_eq x] at ht2
  have dxk : G.dist x k = 3 := by by_contra hk; by_cases hh : G.dist x h = 3 <;> simp [hh, hk] at ht2
  have dxh : G.dist x h = 4 := by
    have le4 := H.diam.2 x h; have ne3 : G.dist x h ≠ 3 := by intro hh; simp [hh, dxk] at ht2
    have := hx.1; rw [SimpleGraph.dist_comm] at this; omega
  have cub2 : ∀ {v}, G.dist x v ≤ 2 → G.degree v = 3 := fun {v} dv =>
    H.cubic v (fun e => by subst e; omega) (fun e => by subst e; omega)
  obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc', -⟩ :=
    exists_three_nbrs (cub2 (by rw [SimpleGraph.dist_self]; omega))
  obtain ⟨f₀, hT₀, -, -, -⟩ := exists_isTree hc cub2 h1 ha2 b2 hb3 ha hb hc' hab hac hbc
  obtain ⟨lk, hlk1, hlk2, hfk⟩ := hT₀.cover₃ hc dxk
  have hanc_rng : 1 ≤ anc lk ∧ anc lk ≤ 3 := by have := anc_of_three lk hlk2 hlk1; omega
  let b1 : ℕ := if anc lk = 1 then 2 else 1
  let b2' : ℕ := if anc lk = 3 then 2 else 3
  have hb1 : 0 < b1 ∧ b1 < 4 ∧ anc lk ≠ b1 := by dsimp [b1]; split_ifs <;> omega
  have hb2' : 0 < b2' ∧ b2' < 4 ∧ anc lk ≠ b2' := by dsimp [b2']; split_ifs <;> omega
  have hbb : b1 ≠ b2' := by dsimp [b1, b2']; split_ifs <;> omega
  have see_hk : ∀ br, 0 < br → br < 4 → anc lk ≠ br →
      G.dist (f₀ br) h = 3 ∨ G.dist (f₀ br) k = 3 := by
    intro br hpos hlt hne
    have dbr : G.dist x (f₀ br) = 1 := by rw [hT₀.dist br (by omega)]; interval_cases br <;> decide
    have wbh : 3 ≤ G.dist h (f₀ br) := by
      have t := dist_le_dist_add hc x (f₀ br) h; rw [dbr] at t; rw [SimpleGraph.dist_comm (u := h)]; omega
    have wbk : 3 ≤ G.dist k (f₀ br) := hfk ▸ H.dist_ge_three_of_anc_ne hT₀ h1 hpos hlt hlk1 hlk2 hne
    have ht := no_t0 (f₀ br) ⟨wbh, wbk⟩; rw [H.excess_eq] at ht
    by_cases hh : G.dist (f₀ br) h = 3
    · exact Or.inl hh
    · right; by_contra hk'; simp [hh, hk'] at ht
  obtain ⟨bh, bk, hbh_r, hbk_r, hbh_ne_k, hbk_ne_k, hbh_bk, d_bh_h, d_bk_k⟩ :
      ∃ bh bk, (0 < bh ∧ bh < 4) ∧ (0 < bk ∧ bk < 4) ∧ anc lk ≠ bh ∧ anc lk ≠ bk ∧ bh ≠ bk ∧
        G.dist (f₀ bh) h = 3 ∧ G.dist (f₀ bk) k = 3 := by
    rcases see_hk b1 hb1.1 hb1.2.1 hb1.2.2 with h1' | k1' <;>
    rcases see_hk b2' hb2'.1 hb2'.2.1 hb2'.2.2 with h2' | k2'
    · exact absurd h2' (fun h2'' => H.no_both_see_rim_tree hT₀ b2 hb3 hb1.1 hb1.2.1 hb2'.1 hb2'.2.1 hbb dxh h1' h2'')
    · exact ⟨b1, b2', ⟨hb1.1, hb1.2.1⟩, ⟨hb2'.1, hb2'.2.1⟩, hb1.2.2, hb2'.2.2, hbb, h1', k2'⟩
    · exact ⟨b2', b1, ⟨hb2'.1, hb2'.2.1⟩, ⟨hb1.1, hb1.2.1⟩, hb2'.2.2, hb1.2.2, hbb.symm, h2', k1'⟩
    · exact absurd k2' (fun k2'' => H.no_both_see_l3_tree hT₀ h1 ha2 hb1.1 hb1.2.1 hb2'.1 hb2'.2.1 hbb
        hlk1 hlk2 hb1.2.2 hb2'.2.2 (hfk.symm ▸ k1') (hfk.symm ▸ k2''))
  obtain ⟨u, hu1, hu2, hau, huk⟩ :=
    exists_horiz_of_dist_three hc hT₀ h1 ha2 hbk_r.1 hbk_r.2 hlk1 hlk2 (hfk.symm ▸ d_bk_k)
  -- Normalize `(bh, u, lk) ↦ (1, 14, 18)`.
  set c₀ := normT2Init bh u lk
  have hσ₀ := isAut_fullAut c₀
  have hT₁ := hT₀.comp hσ₀
  have hinit := normT2Init_ok bh (by simp; omega) u (TreeChart.mem_parents_iff.mpr ⟨hu1, hu2⟩)
    lk (TreeChart.mem_parents_iff.mpr ⟨hlk1, hlk2⟩) (by omega) hbh_ne_k.symm (by omega)
  set f₁ := f₀ ∘ fullAut c₀
  have hf1_1 : f₁ 1 = f₀ bh := congrArg f₀ hinit.1
  have hf1_2 : f₁ 2 = f₀ bk := by change f₀ (fullAut c₀ 2) = f₀ bk; rw [hinit.2.1, hau]
  have hf1_18 : f₁ 18 = k := (congrArg f₀ hinit.2.2.2).trans hfk
  have h1418 : G.Adj (f₁ 14) (f₁ 18) := by
    change G.Adj (f₀ (fullAut c₀ 14)) (f₀ (fullAut c₀ 18)); rw [hinit.2.2.1, hinit.2.2.2]; exact huk
  have d1_h : G.dist (f₁ 1) h = 3 := hf1_1 ▸ d_bh_h
  have d2_k : G.dist (f₁ 2) k = 3 := hf1_2 ▸ d_bk_k
  have d2_nh : G.dist (f₁ 2) h ≠ 3 := fun d2h =>
    H.no_both_see_rim_tree hT₁ b2 hb3 (by decide) (by decide) (by decide) (by decide) (by decide) dxh d1_h d2h
  have wf1 : H.IsW (f₁ 1) := by
    have df1 : G.dist x (f₁ 1) = 1 := by rw [hT₁.dist 1 (by decide)]; decide
    refine ⟨?_, hf1_18 ▸ H.dist_ge_three_of_anc_ne hT₁ h1 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    have t := dist_le_dist_add hc x (f₁ 1) h; rw [df1] at t; rw [SimpleGraph.dist_comm (u := h)]; omega
  have wf2 : H.IsW (f₁ 2) := by
    have df2 : G.dist x (f₁ 2) = 1 := by rw [hT₁.dist 2 (by decide)]; decide
    refine ⟨?_, hf1_18 ▸ H.dist_ge_three_of_anc_ne hT₁ h1 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    have t := dist_le_dist_add hc x (f₁ 2) h; rw [df2] at t; rw [SimpleGraph.dist_comm (u := h)]; omega
  have hxf1 : G.Adj x (f₁ 1) := SimpleGraph.dist_eq_one_iff_adj.mp (by rw [hT₁.dist 1 (by decide)]; decide)
  have hxf2 : G.Adj x (f₁ 2) := SimpleGraph.dist_eq_one_iff_adj.mp (by rw [hT₁.dist 2 (by decide)]; decide)
  -- KEY: `surplus G (f₁ 2) 3 = 0` (from Step 2 + Step 4a since `t(f₁ 2) = 2`)!
  have hb3_f2 : surplus G (f₁ 2) 3 = 0 := by
    have hle1 : surplus G (f₁ 2) 3 ≤ 1 := H.no_b3_eq_2_of_wedge no_t0 wf2 hx hxf2.symm
    have ht_f2 : ∑ w ∈ layer G (f₁ 2) 3, (G.degree w - 3) = 2 := by
      rw [H.excess_eq]; simp [d2_nh, d2_k]
    by_contra hnz
    exact no_b3_t2 (f₁ 2) wf2 (by omega) ht_f2
  -- Extract horizontal edges and rim folds on `hT₁`.
  obtain ⟨hor₁, -, hhor_nd, hhor_len, hhor_v, hhor_all⟩ := MixedHub43.horiz_extract_tree hc hT₁
  obtain ⟨rlist₁, hr_sub, hr_nd, hr_len, hr_v, hr_all⟩ := MixedHub43.fold_extract_tree hc hT₁ H.no4 H.no8
  -- Every `e ∈ hor₁` other than `(14, 18)` lies in `allHorT2_41`!
  have hhor_in : ∀ e ∈ hor₁, e ≠ (14, 18) → e ∈ allHorT2_41 := by
    intro e he hne
    have hv := hhor_v e he
    have hnoA : ¬(e.1 < 14 ∧ e.2 < 14) := by
      rintro ⟨ha1, ha2'⟩
      have h1' : anc e.1 = 1 := by
        have : ∀ v ∈ TreeChart.parents, v < 14 → anc v = 1 := by decide
        exact this e.1 (TreeChart.mem_parents_iff.mpr ⟨hv.1, by omega⟩) ha1
      have h2' : anc e.2 = 1 := by
        have : ∀ v ∈ TreeChart.parents, v < 14 → anc v = 1 := by decide
        exact this e.2 (TreeChart.mem_parents_iff.mpr ⟨by omega, hv.2.2.1⟩) ha2'
      exact H.no_l3_edge_in_w_branch no_a2 hT₁ hv.1 hv.2.1 hv.2.2.1 (h1'.trans h2'.symm) hv.2.2.2 (h1' ▸ wf1)
    have hnoB : ¬(14 ≤ e.1 ∧ e.2 < 18) := by
      rintro ⟨hb1', hb2''⟩
      have h1' : anc e.1 = 2 := by
        have : ∀ v ∈ TreeChart.parents, 14 ≤ v → v < 18 → anc v = 2 := by decide
        exact this e.1 (TreeChart.mem_parents_iff.mpr ⟨hv.1, by omega⟩) hb1' (by omega)
      have h2' : anc e.2 = 2 := by
        have : ∀ v ∈ TreeChart.parents, 14 ≤ v → v < 18 → anc v = 2 := by decide
        exact this e.2 (TreeChart.mem_parents_iff.mpr ⟨by omega, hv.2.2.1⟩) (by omega) hb2''
      exact H.no_l3_edge_in_w_branch no_a2 hT₁ hv.1 hv.2.1 hv.2.2.1 (h1'.trans h2'.symm) hv.2.2.2 (h1' ▸ wf2)
    have hno18 : ¬(e.2 = 18 ∧ e.1 < 18) := by
      rintro ⟨he2, he1⟩
      by_cases hlt14 : e.1 < 14
      · -- `e.1` in branch `1` adjacent to `f₁ 18 = k` → `G.dist (f₁ 1) (f₁ 18) = 3`, contradicting `no_both_see_l3_tree`!
        have ha1 : anc e.1 = 1 := by
          have : ∀ v ∈ TreeChart.parents, v < 14 → anc v = 1 := by decide
          exact this e.1 (TreeChart.mem_parents_iff.mpr ⟨hv.1, by omega⟩) hlt14
        have d1_18 : G.dist (f₁ 1) (f₁ 18) = 3 := by
          have hge : 3 ≤ G.dist (f₁ 1) (f₁ 18) := by
            rw [SimpleGraph.dist_comm]; exact H.dist_ge_three_of_anc_ne hT₁ h1 (by decide) (by decide) (by decide) (by decide) (by decide)
          have hle : G.dist (f₁ 1) (f₁ 18) ≤ 3 := by
            have := dist_le_dist_add hc (f₁ 1) (f₁ e.1) (f₁ 18)
            have de1 : G.dist (f₁ 1) (f₁ e.1) = 2 := ha1 ▸ hT₁.dist_anc hc hv.1 (by omega)
            have hadj : G.Adj (f₁ e.1) (f₁ 18) := he2 ▸ hv.2.2.2
            rw [de1, SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at this; omega
          omega
        exact H.no_both_see_l3_tree hT₁ h1 ha2 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) d1_18 (hf1_18.symm ▸ d2_k)
      · -- `14 ≤ e.1 < 18` and `e ≠ (14, 18)` → second edge from branch `2` to `18`, contradicting `hb3_f2`!
        have hne14 : e.1 ≠ 14 := fun eq => hne (Prod.ext eq he2)
        have ha2' : anc e.1 = 2 := by
          have : ∀ v ∈ TreeChart.parents, 14 ≤ v → v < 18 → anc v = 2 := by decide
          exact this e.1 (TreeChart.mem_parents_iff.mpr ⟨hv.1, by omega⟩) (by omega) he1
        exact H.no_second_edge_to_l3_of_b3_zero hT₁ h1 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) hv.1 (by omega) (by decide) ha2' hne14.symm h1418 (he2 ▸ hv.2.2.2) hb3_f2
    have hfin : ∀ a ∈ TreeChart.parents, ∀ b ∈ TreeChart.parents, a < b →
        ¬(a < 14 ∧ b < 14) → ¬(14 ≤ a ∧ b < 18) → (a, b) ≠ (14, 18) → ¬(b = 18 ∧ a < 18) →
        (a, b) ∈ allHorT2_41 := by decide +kernel
    exact hfin e.1 (TreeChart.mem_parents_iff.mpr ⟨hv.1, by omega⟩)
      e.2 (TreeChart.mem_parents_iff.mpr ⟨by omega, hv.2.2.1⟩) hv.2.1 hnoA hnoB hne hno18
  classical
  let extraHor : List (ℕ × ℕ) := allHorT2_41.filter fun e => decide (G.Adj (f₁ e.1) (f₁ e.2))
  have hex_sub : extraHor.Sublist allHorT2_41 := List.filter_sublist
  have hex_nd : extraHor.Nodup := allHorT2_41_nodup.filter _
  have h1418_nmem : (14, 18) ∉ extraHor := fun hm => (by decide : (14, 18) ∉ allHorT2_41) (hex_sub.subset hm)
  have hall_v : ∀ e ∈ allHorT2_41, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 := by decide +kernel
  have hhor_iff : ∀ e, e ∈ hor₁ ↔ e ∈ ((14, 18) :: extraHor) := by
    intro e; simp only [List.mem_cons, extraHor, List.mem_filter, decide_eq_true_eq]
    constructor
    · intro hm
      by_cases h14 : e = (14, 18)
      · exact Or.inl h14
      · exact Or.inr ⟨hhor_in e hm h14, (hhor_v e hm).2.2.2⟩
    · rintro (rfl | ⟨hm, hadj⟩)
      · exact hhor_all 14 18 (by decide) (by decide) (by decide) h1418
      · have hv := hall_v e hm; exact hhor_all e.1 e.2 hv.1 hv.2.1 hv.2.2 hadj
  have hhor_card_eq : hor₁.length = extraHor.length + 1 := by
    have hnd2 : ((14, 18) :: extraHor).Nodup := List.nodup_cons.mpr ⟨h1418_nmem, hex_nd⟩
    have hs : hor₁.toFinset = ((14, 18) :: extraHor).toFinset := by ext e; simp only [List.mem_toFinset, hhor_iff]
    have c1 := List.toFinset_card_of_nodup hhor_nd; have c2 := List.toFinset_card_of_nodup hnd2
    rw [hs] at c1; simp only [List.length_cons] at c2; omega
  -- Fold bounds: no disjoint folds, `fc[2] = 0`, `fc[1] ≤ 1`, `fc[3] ≤ 2` ⇒ `rlist₁.length ≤ 3`!
  have hnd_f : hasDisjointFoldsTree (rlist₁.map Prod.snd) = false :=
    H.hasDisjointFoldsTree_eq_false hT₁ hr_nd fun t ht =>
      let hv := hr_v t ht; ⟨hv.1, hv.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2⟩
  have hnoB_fold : ∀ e ∈ rlist₁.map Prod.snd, anc e.1 ≠ 2 := by
    intro e he ha2'
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
    have hv := hr_v t ht
    have hs := H.one_le_surplus_of_fold hT₁ b2 hb3 hv.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1
      hv.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2
    rw [ha2'] at hs; omega
  have hr_sub_ac : (rlist₁.map Prod.snd).Sublist foldsAC := sublist_foldsAC_of hr_sub hnoB_fold
  have hfc1_le : foldCountTree (rlist₁.map Prod.snd) 1 ≤ 1 := by
    by_contra hgt
    have h2l : 2 ≤ (rlist₁.filter fun t => anc t.2.1 == 1).length := by
      have : foldCountTree (rlist₁.map Prod.snd) 1 = (rlist₁.filter fun t => anc t.2.1 == 1).length := by
        simp [foldCountTree, List.filter_map, Function.comp_def]
      omega
    match hfl : rlist₁.filter fun t => anc t.2.1 == 1, h2l with
    | [], h => rw [hfl] at h; simp at h
    | [_], h => rw [hfl] at h; simp at h
    | t₁ :: t₂ :: _, _ =>
      have hnd_s : ((rlist₁.filter fun t => anc t.2.1 == 1).map Prod.fst).Nodup :=
        hr_nd.sublist (List.filter_sublist.map Prod.fst)
      rw [hfl, List.map_cons, List.map_cons, List.nodup_cons] at hnd_s
      have hr12 : t₁.1 ≠ t₂.1 := fun e => hnd_s.1 (by simp [e])
      have m1 : t₁ ∈ rlist₁.filter fun t => anc t.2.1 == 1 := hfl ▸ by simp
      have m2 : t₂ ∈ rlist₁.filter fun t => anc t.2.1 == 1 := hfl ▸ by simp
      rw [List.mem_filter, beq_iff_eq] at m1 m2
      have v1 := hr_v t₁ m1.1; have v2 := hr_v t₂ m2.1
      have h2 := H.two_le_surplus_of_two_folds hT₁ b2 hb3 v1.1 v2.1 hr12
        v1.2.2.1 v1.2.2.2.1 v1.2.2.2.2.1 v2.2.2.1 v2.2.2.2.1 v2.2.2.2.2.1 (m1.2.trans m2.2.symm)
        v1.2.2.2.2.2.2.1 v1.2.2.2.2.2.2.2 v2.2.2.2.2.2.2.1 v2.2.2.2.2.2.2.2
      rw [m1.2] at h2
      have hle1 := H.no_b3_eq_2_of_wedge no_t0 wf1 hx hxf1.symm
      omega
  have hfc3_le : foldCountTree (rlist₁.map Prod.snd) 3 ≤ 2 := foldCountTree_le_two hr_sub hnd_f 3
  have hfc2_0 : foldCountTree (rlist₁.map Prod.snd) 2 = 0 := by
    unfold foldCountTree; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro e he; simp [hnoB_fold e he]
  have hfc_sum : foldCountTree (rlist₁.map Prod.snd) 1 + foldCountTree (rlist₁.map Prod.snd) 3 = rlist₁.length := by
    have hall : ∀ e ∈ rlist₁.map Prod.snd, anc e.1 = 1 ∨ anc e.1 = 3 := fun e he => by
      have hv := MixedHub43.validFolds_spec (hr_sub.subset he)
      have ha := anc_of_three e.1 (by omega) hv.1
      have hnb := hnoB_fold e he; omega
    have haux : ∀ fs : List (ℕ × ℕ), (∀ e ∈ fs, anc e.1 = 1 ∨ anc e.1 = 3) →
        foldCountTree fs 1 + foldCountTree fs 3 = fs.length := by
      intro fs; induction fs with
      | nil => intro _; rfl
      | cons e rest ih =>
        intro h; have he := h e List.mem_cons_self
        have ih' := ih (fun e' he' => h e' (List.mem_cons_of_mem e he'))
        unfold foldCountTree at ih' ⊢; simp only [List.filter_cons, List.length_cons]
        rcases he with h | h <;> simp [h] <;> omega
    rw [haux _ hall, List.length_map]
  have hr_le3 : rlist₁.length ≤ 3 := by omega
  have hdeg₁ : ∀ l, 10 ≤ l → l < 22 → G.degree (f₁ l) = 3 + excessOf [(18, 2)] l := by
    intro l hl1 hl2
    by_cases h18 : l = 18
    · subst h18; rw [hf1_18, H.dk]; decide
    · have nh : f₁ l ≠ h := fun e => by have := (hT₁.dists_three hl1 hl2).1; rw [e] at this; omega
      have nk : f₁ l ≠ k := fun e => h18 (hT₁.inj l hl2 18 (by decide) (e.trans hf1_18.symm))
      rw [H.cubic _ nh nk]; simp [excessOf, Ne.symm h18]
  have hfeas₁ : isFeas [(18, 2)] ((14, 18) :: extraHor) (rlist₁.map Prod.snd) = true := by
    have hnd2 : ((14, 18) :: extraHor).Nodup := List.nodup_cons.mpr ⟨h1418_nmem, hex_nd⟩
    have hv2 : ∀ e ∈ ((14, 18) :: extraHor), 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 ∧ G.Adj (f₁ e.1) (f₁ e.2) :=
      fun e he => hhor_v e ((hhor_iff e).mpr he)
    exact MixedHub43.isFeas_of_tree hT₁ hdeg₁ hnd2 hv2 hr_nd
      (fun t ht => let hv := hr_v t ht; ⟨hv.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2⟩)
  -- Shared dispatcher once `(code < 512, s ∈ orbitsT2)` is obtained!
  have dispatch : ∀ (code : ℕ) (s : T2Spec),
      code < 512 → fullAut code 18 = 18 → s ∈ orbitsT2 →
      mapsEdgeSet (fullAut code) s.1 ((14, 18) :: extraHor) = true →
      mapsEdgeSet (fullAut code) s.2 (rlist₁.map Prod.snd) = true → False := by
    intro code s hc512 hfix18 hs_mem hs_hm hs_fm
    obtain ⟨hsh_nd, hsh_v, hsf_nd, hsf_v, hsn⟩ := orbitsT2_spec hs_mem
    have hσ := isAut_fullAut code
    have hT₂ := hT₁.comp hσ
    have hfk₂ : (f₁ ∘ fullAut code) 18 = k := by change f₁ (fullAut code 18) = k; rw [hfix18, hf1_18]
    have hfix1 : (f₁ ∘ fullAut code) 1 = f₁ 1 := by
      change f₁ (fullAut code 1) = f₁ 1; rw [(fullAut_fix_all hc512).1]
    obtain ⟨hhor2_adj, hhor2_all⟩ := MixedHub43.horiz_transfer hT₁ hσ hs_hm hsh_v
      (fun d hd => (hhor_v d ((hhor_iff d).mpr hd)).2.2.2)
      (fun a b ha hab hb hadj => (hhor_iff (a, b)).mp (hhor_all a b ha hab hb hadj))
    obtain ⟨rlist₂, hsnd₂, hnd₂, hv₂, hall₂⟩ := MixedHub43.fold_transfer hT₁ hσ hsf_v hr_nd
      (fun t ht => let hv := hr_v t ht; ⟨hv.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2⟩)
      hr_all hs_fm hsf_nd H.no4
    have hdeg₂ : ∀ l, 10 ≤ l → l < 22 → G.degree ((f₁ ∘ fullAut code) l) = 3 + excessOf [(18, 2)] l := by
      intro l hl1 hl2
      by_cases h18 : l = 18
      · subst h18; rw [hfk₂, H.dk]; decide
      · have nh : (f₁ ∘ fullAut code) l ≠ h := fun e => by have := (hT₂.dists_three hl1 hl2).1; rw [e] at this; omega
        have nk : (f₁ ∘ fullAut code) l ≠ k := fun e => h18 (hT₂.inj l hl2 18 (by decide) (e.trans hfk₂.symm))
        rw [H.cubic _ nh nk]; simp [excessOf, Ne.symm h18]
    obtain ⟨-, g, hgtree, hEr, hE, hCl, hfar, hsurj⟩ := TreeChart.exists_labels hc hT₂
      (n := 41) (near := [(18, 2)]) (hor := s.1) (rlist := rlist₂)
      hdeg₂ hsh_nd hsh_v hhor2_adj hhor2_all hnd₂ hv₂
      (fun r' dr' => nbrAt_le_two_of_tree hc hT₂ H.no4 H.no8 dr') hall₂
      (by rw [show rlist₂.length = s.2.length by rw [← List.length_map Prod.snd, hsnd₂], hsnd₂]; exact hsn)
    rw [hsnd₂] at hEr hE hCl hsurj
    obtain ⟨ph, hph1, hph2, hgph, hbr⟩ := hsurj h dxh
    have df1' : G.dist x ((f₁ ∘ fullAut code) 1) = 1 := by rw [hT₂.dist 1 (by decide)]; decide
    obtain ⟨p, q, h1p, hpq, hqh, dp, dq⟩ := dist_three_step_layer4 hc df1' dxh (hfix1.symm ▸ d1_h)
    obtain ⟨l1, hl1a, hl1b, rfl⟩ := hT₂.cover₃ hc dq
    have hpl1 : p = (f₁ ∘ fullAut code) (par l1) := hT₂.up l1 hl1a hl1b p hpq.symm dp
    have hanc1 : anc l1 = 1 := by
      obtain ⟨j, hj, hmj, heq⟩ := hT₂.nbr (par l1) (par_lt_ten l1 hl1b) _ (hpl1 ▸ h1p.symm)
      have hj1 : j = 1 := hT₂.inj j hj 1 (by decide) heq.symm; rw [hj1] at hmj
      rcases hmj with ⟨h', -⟩ | ⟨h', -⟩
      · rw [par_par_eq_anc l1 hl1b hl1a] at h'; exact h'.symm
      · have hp4 := (anc_of_three l1 hl1b hl1a).2.2.2.1
        have hp1 : par 1 = 0 := by decide
        omega
    have hph_br1 : rimBranch [(18, 2)] s.1 s.2 ph = 1 := (hbr l1 hl1a hl1b hqh).trans hanc1
    have hph_mem : ph ∈ branchRim 41 [(18, 2)] s.1 s.2 1 :=
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨ph - 22, List.mem_range.mpr (by omega), by omega⟩, decide_eq_true hph_br1⟩
    exact H.false_of_chart_labels_init0_swap g hEr hE hCl hfar hph2 (by decide) hgph
      ((hgtree 18 (by decide)).trans hfk₂) (refuted_t2 s hs_mem ph hph_mem)
  -- `2 * (extraHor.length + 1) + rlist₁.length = 7` and `rlist₁.length ≤ 3` → `(2, 1)` or `(1, 3)`!
  have hsum5 : 2 * extraHor.length + rlist₁.length = 5 := by omega
  have hget_hor : ∀ e ∈ allHorT2_41, allHorT2_41.getD (allHorT2_41.idxOf e) (10, 14) = e := fun e he => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_idxOf he]; rfl
  by_cases h2e : extraHor.length = 2
  · -- **Subcase `3h1f`**
    have hr1 : rlist₁.length = 1 := by omega
    match hxl : extraHor, h2e, hrl : rlist₁, hr1 with
    | [e₁, e₂], _, [t₀], _ =>
      have me1 : e₁ ∈ allHorT2_41 := hex_sub.subset (by simp)
      have me2 : e₂ ∈ allHorT2_41 := hex_sub.subset (by simp)
      have hij := sublist_idx_lt_t2 allHorT2_41_nodup hex_sub
      have hej : allHorT2_41.idxOf e₂ < 46 := allHorT2_41_len ▸ List.idxOf_lt_length_of_mem me2
      have mfd : t₀.2 ∈ foldsAC := hr_sub_ac.subset (by simp)
      have hfi : foldsAC.idxOf t₀.2 < 8 := foldsAC_len ▸ List.idxOf_lt_length_of_mem mfd
      set ei := allHorT2_41.idxOf e₁; set ej := allHorT2_41.idxOf e₂; set fi := foldsAC.idxOf t₀.2
      have hge1 := hget_hor e₁ me1; have hge2 := hget_hor e₂ me2
      have hgf : foldsAC.getD fi (10, 12) = t₀.2 := by rw [List.getD_eq_getElem?_getD, List.getElem?_idxOf mfd]; rfl
      have hok := lookupT2_3h1f_ok ei ej fi (by omega) hej hij hfi
        (by rw [hge1, hge2, hgf]; simpa using hfeas₁)
      rw [hge1, hge2, hgf] at hok
      set r := lookupT2_3h1f ei ej fi
      exact dispatch r.1.1 r.2 hok.1 hok.2.1 hok.2.2.1 hok.2.2.2.1 (by simpa using hok.2.2.2.2)
  · -- **Subcase `2h3f`** (`fc[1] = 1, fc[3] = 2`)
    have h1e : extraHor.length = 1 := by omega
    have hr3 : rlist₁.length = 3 := by omega
    match hxl : extraHor, h1e, hrl : rlist₁, hr3 with
    | [e₁], _, [t₁, t₂, t₃], _ =>
      have me1 : e₁ ∈ allHorT2_41 := hex_sub.subset (by simp)
      have hei : allHorT2_41.idxOf e₁ < 46 := allHorT2_41_len ▸ List.idxOf_lt_length_of_mem me1
      have hsub3 : [t₁.2, t₂.2, t₃.2].Sublist foldsAC := by simpa using hr_sub_ac
      have hfc1_eq : foldCountTree [t₁.2, t₂.2, t₃.2] 1 = 1 := by
        have hsum3 : foldCountTree [t₁.2, t₂.2, t₃.2] 1 + foldCountTree [t₁.2, t₂.2, t₃.2] 3 = 3 := by simpa [hrl] using hfc_sum
        have hle1 : foldCountTree [t₁.2, t₂.2, t₃.2] 1 ≤ 1 := by simpa [hrl] using hfc1_le
        have hle3 : foldCountTree [t₁.2, t₂.2, t₃.2] 3 ≤ 2 := by simpa [hrl] using hfc3_le
        omega
      have hfc3_eq : foldCountTree [t₁.2, t₂.2, t₃.2] 3 = 2 := by
        have hsum3 : foldCountTree [t₁.2, t₂.2, t₃.2] 1 + foldCountTree [t₁.2, t₂.2, t₃.2] 3 = 3 := by simpa [hrl] using hfc_sum
        omega
      -- Since `foldsAC = foldsA ++ foldsC`, `t₁.2 ∈ foldsA` and `[t₂.2, t₃.2].Sublist foldsC`!
      have hsplit : t₁.2 ∈ foldsA ∧ anc t₂.2.1 = 3 ∧ anc t₃.2.1 = 3 := by
        have hfin : ∀ xs ∈ foldsAC.sublists, xs.length = 3 →
            foldCountTree xs 1 = 1 → foldCountTree xs 3 = 2 →
            xs.getD 0 (10, 12) ∈ foldsA ∧ anc (xs.getD 1 (10, 12)).1 = 3 ∧ anc (xs.getD 2 (10, 12)).1 = 3 := by
          decide +kernel
        simpa using hfin [t₁.2, t₂.2, t₃.2] (List.mem_sublists.mpr hsub3) rfl hfc1_eq hfc3_eq
      have hsub_c : [t₂.2, t₃.2].Sublist foldsC :=
        sublist_foldsC_of_ac ((List.Sublist.cons t₁.2 (List.Sublist.refl [t₂.2, t₃.2])).trans hsub3)
          (fun e he => by simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> tauto)
      have ma : t₁.2 ∈ foldsA := hsplit.1
      have mc1 : t₂.2 ∈ foldsC := hsub_c.subset (by simp)
      have mc2 : t₃.2 ∈ foldsC := hsub_c.subset (by simp)
      have hcc := sublist_idx_lt_t2 foldsC_nodup hsub_c
      have hai : foldsA.idxOf t₁.2 < 4 := foldsA_len ▸ List.idxOf_lt_length_of_mem ma
      have hcj : foldsC.idxOf t₃.2 < 4 := foldsC_len ▸ List.idxOf_lt_length_of_mem mc2
      set ei := allHorT2_41.idxOf e₁; set ai := foldsA.idxOf t₁.2
      set ci := foldsC.idxOf t₂.2; set cj := foldsC.idxOf t₃.2
      have hge := hget_hor e₁ me1
      have hga : foldsA.getD ai (10, 12) = t₁.2 := by rw [List.getD_eq_getElem?_getD, List.getElem?_idxOf ma]; rfl
      have hgc1 : foldsC.getD ci (18, 20) = t₂.2 := by rw [List.getD_eq_getElem?_getD, List.getElem?_idxOf mc1]; rfl
      have hgc2 : foldsC.getD cj (18, 20) = t₃.2 := by rw [List.getD_eq_getElem?_getD, List.getElem?_idxOf mc2]; rfl
      have hok := lookupT2_2h3f_ok ei ai ci cj hei hai (by omega) hcj hcc
        (by rw [hga, hgc1, hgc2]; simpa using hnd_f)
        (by rw [hge, hga, hgc1, hgc2]; simpa using hfeas₁)
      rw [hge, hga, hgc1, hgc2] at hok
      set r := lookupT2_2h3f ei ai ci cj
      exact dispatch r.1.1 r.2 hok.1 hok.2.1 hok.2.2.1 hok.2.2.2.1 (by simpa using hok.2.2.2.2)

end Hyp

end MathProofs.ErdosGyarfas.DiameterFour.MixedHub41
