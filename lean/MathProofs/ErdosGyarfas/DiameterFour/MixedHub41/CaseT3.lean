import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.Basic
import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.NormalizeT3_A
import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.NormalizeT3_B
import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.NormalizeT3_C

/-!
# Mixed hubs at order 41: Step 7 (`b₃ = 0, t = 3`)

Assuming `no_t0`, `no_a2`, `no_t2`, `all_t3` (every W-root has `t = 3`), and `no_b3_wedge`
(every W-edge root has `b₃ = 0`), no W-root has `b₃ = 0` and `t = 3` (`Hyp.no_b3_eq_0_t3`):
* `no_t3_same_branch` separates `h` and `k` into distinct branches; the third branch root is a
  W-vertex adjacent to `x` (hence a W-edge root), so it has `t = 3`, `a₂ = 0`, and `b₃ = 0`.
* Normalizing `(u_h, lh, lk) ↦ (10, 14, 18)` and swapping `12 ↔ 13` if needed gives forced L3 edges
  `(10, 14)` and `(u, 18)` with `u ∈ {10, 11, 12}`.
* `b₃(f 1) = 0` eliminates all folds in branch `1` and all additional edges from branch `1` to `14`
  or `18` (`no_second_edge_to_l3_of_b3_zero`); `no_a2` eliminates internal L3 edges in branch `1`;
  `no_disjoint_folds_tree` bounds branches `2` and `3` to `≤ 2` intersecting folds each.
* The remaining subcases `(0, 4)`, `(1, 2)`, and `(2, 0)` normalize via `NormalizeT3_A/B/C` to the
  `2,479` orbits of `CertsT3.refuted_t3`.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub41

open SimpleGraph Finset RootedTree TreeChart
open MixedHub43.Defs MixedHub41.Defs CertsT3 NormalizeT3_A NormalizeT3_B NormalizeT3_C

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def leafBitsOf3 (b off : ℕ) : ℕ :=
  let s := off / 2; let l0 := off % 2
  (s <<< (3 * b)) ||| (l0 <<< (3 * b + 1 + s))

private def normT3Init (u lh lk : ℕ) : ℕ :=
  let b1 := (u - 10) / 4; let b2 := (lh - 10) / 4
  let p := match b1, b2 with
    | 0, 1 => 0 | 1, 0 => 1 | 0, 2 => 2 | 1, 2 => 3 | 2, 0 => 4 | _, _ => 5
  512 * p + (leafBitsOf3 0 ((u - 10) % 4) ||| leafBitsOf3 1 ((lh - 10) % 4) ||| leafBitsOf3 2 ((lk - 10) % 4))

private theorem normT3Init_ok : ∀ u ∈ TreeChart.parents, ∀ lh ∈ TreeChart.parents, ∀ lk ∈ TreeChart.parents,
    anc u ≠ anc lh → anc u ≠ anc lk → anc lh ≠ anc lk →
    fullAut (normT3Init u lh lk) 1 = anc u ∧
    fullAut (normT3Init u lh lk) 10 = u ∧
    fullAut (normT3Init u lh lk) 14 = lh ∧
    fullAut (normT3Init u lh lk) 18 = lk := by decide +kernel

private theorem fullAut4_spec :
    fullAut 4 1 = 1 ∧ fullAut 4 10 = 10 ∧ fullAut 4 12 = 13 ∧ fullAut 4 14 = 14 ∧ fullAut 4 18 = 18 := by
  decide

private theorem allHorT3_41_nodup : allHorT3_41.Nodup := by decide +kernel
private theorem allHorT3_41_len : allHorT3_41.length = 52 := by decide +kernel
private theorem foldsBC_nodup_41 : foldsBC.Nodup := by decide +kernel
private theorem foldsBC_len_41 : foldsBC.length = 8 := by decide +kernel
private theorem foldsB_nodup_41 : foldsB.Nodup := by decide +kernel
private theorem foldsB_len_41 : foldsB.length = 4 := by decide +kernel
private theorem foldsC_nodup_41 : foldsC.Nodup := by decide +kernel
private theorem foldsC_len_41 : foldsC.length = 4 := by decide +kernel

private def checkT3Spec (s : T3Spec) : Bool :=
  s.1.Nodup && (s.1.all fun e => 10 ≤ e.1 && e.1 < e.2 && e.2 < 22) &&
  s.2.Nodup && (s.2.all fun e => 10 ≤ e.1 && e.1 < e.2 && e.2 < 22 && anc e.1 == anc e.2) &&
  (22 + s.2.length + (TreeChart.freshSlots [(14, 1), (18, 2)] s.1 s.2).length == 41)

private theorem orbitsT3_check_base : CertsT3_Base.orbits.all checkT3Spec = true := by decide +kernel
private theorem orbitsT3_check_00 : CertsT3_00.orbits.all checkT3Spec = true := by decide +kernel
private theorem orbitsT3_check_01 : CertsT3_01.orbits.all checkT3Spec = true := by decide +kernel

private theorem orbitsT3_spec {s : T3Spec} (hs : s ∈ orbitsT3) :
    s.1.Nodup ∧ (∀ e ∈ s.1, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22) ∧
    s.2.Nodup ∧ (∀ e ∈ s.2, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 ∧ anc e.1 = anc e.2) ∧
    22 + s.2.length + (TreeChart.freshSlots [(14, 1), (18, 2)] s.1 s.2).length = 41 := by
  have hchk : checkT3Spec s = true := by
    simp only [orbitsT3, List.mem_append] at hs
    rcases hs with (h | h) | h
    · exact List.all_eq_true.mp orbitsT3_check_base s h
    · exact List.all_eq_true.mp orbitsT3_check_00 s h
    · exact List.all_eq_true.mp orbitsT3_check_01 s h
  unfold checkT3Spec at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hchk
  exact ⟨hchk.1.1.1.1, fun e he => let h := hchk.1.1.1.2 e he; ⟨h.1.1, h.1.2, h.2⟩,
    hchk.1.1.2, fun e he => let h := hchk.1.2 e he; ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩, hchk.2⟩

private theorem sublist_idx_lt_t3 {α : Type*} [DecidableEq α] {xs : List α} (hnd : xs.Nodup)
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

private theorem sublist_foldsBC_of_41 {fs : List (ℕ × ℕ)} (hsub : fs.Sublist validFolds)
    (hbc : ∀ e ∈ fs, anc e.1 ≠ 1) : fs.Sublist foldsBC := by
  have heq : foldsBC = validFolds.filter fun f => 14 ≤ f.1 := by decide
  rw [heq]
  have hfilt : fs.filter (fun f => 14 ≤ f.1) = fs := by
    rw [List.filter_eq_self]; intro e he
    have hv := MixedHub43.validFolds_spec (hsub.subset he)
    have h1 := hbc e he
    have : ∀ u ∈ TreeChart.parents, anc u ≠ 1 → decide (14 ≤ u) = true := by decide
    exact this e.1 (TreeChart.mem_parents_iff.mpr ⟨hv.1, by omega⟩) h1
  rw [← hfilt]; exact hsub.filter _

private theorem sublist_foldsB_of_bc {fs : List (ℕ × ℕ)} (hsub : fs.Sublist foldsBC)
    (hB : ∀ e ∈ fs, anc e.1 = 2) : fs.Sublist foldsB := by
  have heq : foldsB = foldsBC.filter fun f => f.1 < 18 := by decide
  rw [heq]
  have hfilt : fs.filter (fun f => f.1 < 18) = fs := by
    rw [List.filter_eq_self]; intro e he
    have hv := MixedHub43.validFolds_spec ((by decide : foldsBC.Sublist validFolds).subset (hsub.subset he))
    have h2 := hB e he
    have : ∀ u ∈ TreeChart.parents, anc u = 2 → decide (u < 18) = true := by decide
    exact this e.1 (TreeChart.mem_parents_iff.mpr ⟨hv.1, by omega⟩) h2
  rw [← hfilt]; exact hsub.filter _

private theorem sublist_foldsC_of_bc {fs : List (ℕ × ℕ)} (hsub : fs.Sublist foldsBC)
    (hC : ∀ e ∈ fs, anc e.1 = 3) : fs.Sublist foldsC := by
  have heq : foldsC = foldsBC.filter fun f => 18 ≤ f.1 := by decide
  rw [heq]
  have hfilt : fs.filter (fun f => 18 ≤ f.1) = fs := by
    rw [List.filter_eq_self]; intro e he
    have hv := MixedHub43.validFolds_spec ((by decide : foldsBC.Sublist validFolds).subset (hsub.subset he))
    have h3 := hC e he
    have : ∀ u ∈ TreeChart.parents, anc u = 3 → decide (18 ≤ u) = true := by decide
    exact this e.1 (TreeChart.mem_parents_iff.mpr ⟨hv.1, by omega⟩) h3
  rw [← hfilt]; exact hsub.filter _

variable {h k : V}

namespace Hyp

variable (H : Hyp G h k)
include H

/-- **Step 7 (`b₃ = 0, t = 3`).** Once all W-roots have `a₂ = 0` and `t = 3`, and every W-edge root
has `b₃ = 0`, no W-root has `b₃ = 0` and `t = 3`. -/
theorem no_b3_eq_0_t3
    (no_t0 : ∀ w : V, H.IsW w → 1 ≤ ∑ u ∈ layer G w 3, (G.degree u - 3))
    (no_a2 : ∀ w : V, H.IsW w → horiz G w 2 = 0)
    (no_t2 : ∀ w : V, H.IsW w → ∑ u ∈ layer G w 3, (G.degree u - 3) ≠ 2)
    (all_t3 : ∀ w : V, H.IsW w → G.dist w h = 3 ∧ G.dist w k = 3)
    (no_b3_wedge : ∀ w : V, H.IsWEdgeRoot w → surplus G w 3 = 0)
    {x : V} (hx : H.IsW x)
    (hb3 : surplus G x 3 = 0) (ht3 : ∑ u ∈ layer G x 3, (G.degree u - 3) = 3) : False := by
  have hc := H.conn
  have hid := H.identity hx.1 hx.2
  have ha2 := no_a2 x hx
  obtain ⟨m1, hm1⟩ := even_horiz (G := G) x 1
  have h1 : horiz G x 1 = 0 := by omega
  have b2 : surplus G x 2 = 0 := by omega
  rw [ht3] at hid
  rw [H.excess_eq x] at ht3
  have dxh : G.dist x h = 3 := by by_contra hh; by_cases hk : G.dist x k = 3 <;> simp [hh, hk] at ht3
  have dxk : G.dist x k = 3 := by by_contra hk; by_cases hh : G.dist x h = 3 <;> simp [hh, hk] at ht3
  have cub2 : ∀ {v}, G.dist x v ≤ 2 → G.degree v = 3 := fun {v} dv =>
    H.cubic v (fun e => by subst e; omega) (fun e => by subst e; omega)
  obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc', -⟩ :=
    exists_three_nbrs (cub2 (by rw [SimpleGraph.dist_self]; omega))
  obtain ⟨f₀, hT₀, -, -, -⟩ := exists_isTree hc cub2 h1 ha2 b2 hb3 ha hb hc' hab hac hbc
  obtain ⟨lh, hlh1, hlh2, hfh⟩ := hT₀.cover₃ hc dxh
  obtain ⟨lk, hlk1, hlk2, hfk⟩ := hT₀.cover₃ hc dxk
  have hanc_ne : anc lh ≠ anc lk := fun hsame =>
    H.no_t3_same_branch no_t0 no_t2 hT₀ h1 ha2 hlh1 hlh2 hlk1 hlk2 hfh hfk hsame
  have hlh_r := anc_of_three lh hlh2 hlh1
  have hlk_r := anc_of_three lk hlk2 hlk1
  let br : ℕ := 6 - anc lh - anc lk
  have hbr : 0 < br ∧ br < 4 ∧ anc lh ≠ br ∧ anc lk ≠ br := by dsimp [br]; omega
  have wbr : H.IsW (f₀ br) :=
    ⟨hfh ▸ H.dist_ge_three_of_anc_ne hT₀ h1 hbr.1 hbr.2.1 hlh1 hlh2 hbr.2.2.1,
     hfk ▸ H.dist_ge_three_of_anc_ne hT₀ h1 hbr.1 hbr.2.1 hlk1 hlk2 hbr.2.2.2⟩
  obtain ⟨dbr_h, dbr_k⟩ := all_t3 (f₀ br) wbr
  obtain ⟨uh, huh1, huh2, hauh, huh⟩ := exists_horiz_of_dist_three hc hT₀ h1 ha2 hbr.1 hbr.2.1 hlh1 hlh2 (hfh.symm ▸ dbr_h)
  -- Normalize `(uh, lh, lk) ↦ (10, 14, 18)`.
  set c₀ := normT3Init uh lh lk
  have hσ₀ := isAut_fullAut c₀
  have hT₁ := hT₀.comp hσ₀
  have hinit := normT3Init_ok uh (TreeChart.mem_parents_iff.mpr ⟨huh1, huh2⟩)
    lh (TreeChart.mem_parents_iff.mpr ⟨hlh1, hlh2⟩)
    lk (TreeChart.mem_parents_iff.mpr ⟨hlk1, hlk2⟩)
    (by omega) (by omega) hanc_ne
  set f₁ := f₀ ∘ fullAut c₀
  have hf1_1 : f₁ 1 = f₀ br := by change f₀ (fullAut c₀ 1) = f₀ br; rw [hinit.1, hauh]
  have hf1_14 : f₁ 14 = h := (congrArg f₀ hinit.2.2.1).trans hfh
  have hf1_18 : f₁ 18 = k := (congrArg f₀ hinit.2.2.2).trans hfk
  have h1014_1 : G.Adj (f₁ 10) (f₁ 14) := by
    change G.Adj (f₀ (fullAut c₀ 10)) (f₀ (fullAut c₀ 14)); rw [hinit.2.1, hinit.2.2.1]; exact huh
  -- Since `G.dist (f₁ 1) k = 3`, find `u₀` in branch `1` adjacent to `f₁ 18`, and swap `12 ↔ 13` if `u₀ = 13`!
  obtain ⟨u₀, hu01, hu02, hau0, hu0k⟩ :=
    exists_horiz_of_dist_three hc hT₁ h1 ha2 (b := 1) (c := 18) (by decide) (by decide) (by decide) (by decide)
      (by rw [hf1_1, hf1_18]; exact dbr_k)
  have hu0_rng : u₀ ∈ [10, 11, 12, 13] := by
    have : ∀ v ∈ TreeChart.parents, anc v = 1 → v ∈ [10, 11, 12, 13] := by decide
    exact this u₀ (TreeChart.mem_parents_iff.mpr ⟨hu01, hu02⟩) hau0
  set c₁ : ℕ := if u₀ = 13 then 4 else 0
  set u : ℕ := if u₀ = 13 then 12 else u₀
  have hu_mem : u ∈ [10, 11, 12] := by
    dsimp only [u]; split_ifs with h13
    · simp
    · simp at hu0_rng ⊢; omega
  have hσ₁ := isAut_fullAut c₁
  have hT₂ := hT₁.comp hσ₁
  set f₂ := f₁ ∘ fullAut c₁
  have hfull0 : ∀ v ∈ List.range 22, fullAut 0 v = v := by decide
  have hf2_1 : f₂ 1 = f₁ 1 := by
    change f₁ (fullAut c₁ 1) = f₁ 1; dsimp [c₁]; split_ifs; exact congrArg f₁ fullAut4_spec.1; rfl
  have hf2_14 : f₂ 14 = h := by
    change f₁ (fullAut c₁ 14) = h; dsimp [c₁]; split_ifs
    · rw [fullAut4_spec.2.2.2.1, hf1_14]
    · exact hf1_14
  have hf2_18 : f₂ 18 = k := by
    change f₁ (fullAut c₁ 18) = k; dsimp [c₁]; split_ifs
    · rw [fullAut4_spec.2.2.2.2, hf1_18]
    · exact hf1_18
  have h1014 : G.Adj (f₂ 10) (f₂ 14) := by
    change G.Adj (f₁ (fullAut c₁ 10)) (f₁ (fullAut c₁ 14)); dsimp [c₁]; split_ifs
    · rw [fullAut4_spec.2.1, fullAut4_spec.2.2.2.1]; exact h1014_1
    · exact h1014_1
  have hu18 : G.Adj (f₂ u) (f₂ 18) := by
    change G.Adj (f₁ (fullAut c₁ u)) (f₁ (fullAut c₁ 18)); dsimp [c₁, u]; split_ifs with h13
    · rw [fullAut4_spec.2.2.1, fullAut4_spec.2.2.2.2, ← h13]; exact hu0k
    · rw [hfull0 u₀ (List.mem_range.mpr hu02), hfull0 18 (by decide)]; exact hu0k
  have wf1 : H.IsW (f₂ 1) := by rw [hf2_1, hf1_1]; exact wbr
  have hxf1 : G.Adj x (f₂ 1) := SimpleGraph.dist_eq_one_iff_adj.mp (by rw [hT₂.dist 1 (by decide)]; decide)
  have hb3_f1 : surplus G (f₂ 1) 3 = 0 := no_b3_wedge (f₂ 1) ⟨wf1, x, hxf1.symm, hx⟩
  -- Extract horizontal edges and rim folds on `hT₂`.
  obtain ⟨hor₂, -, hhor_nd, hhor_len, hhor_v, hhor_all⟩ := MixedHub43.horiz_extract_tree hc hT₂
  obtain ⟨rlist₂, hr_sub, hr_nd, hr_len, hr_v, hr_all⟩ := MixedHub43.fold_extract_tree hc hT₂ H.no4 H.no8
  -- Every `e ∈ hor₂` other than `(10, 14)` and `(u, 18)` lies in `allHorT3_41`!
  have hhor_in : ∀ e ∈ hor₂, e ≠ (10, 14) → e ≠ (u, 18) → e ∈ allHorT3_41 := by
    intro e he hne1 hne2
    have hv := hhor_v e he
    have hnoA : ¬(e.1 < 14 ∧ e.2 < 14) := by
      rintro ⟨ha1, ha2'⟩
      have h1' : anc e.1 = 1 := by
        have : ∀ v ∈ TreeChart.parents, v < 14 → anc v = 1 := by decide
        exact this e.1 (TreeChart.mem_parents_iff.mpr ⟨hv.1, by omega⟩) ha1
      have h2' : anc e.2 = 1 := by
        have : ∀ v ∈ TreeChart.parents, v < 14 → anc v = 1 := by decide
        exact this e.2 (TreeChart.mem_parents_iff.mpr ⟨by omega, hv.2.2.1⟩) ha2'
      exact H.no_l3_edge_in_w_branch no_a2 hT₂ hv.1 hv.2.1 hv.2.2.1 (h1'.trans h2'.symm) hv.2.2.2 (h1' ▸ wf1)
    have hno1418 : ¬(e.1 < 14 ∧ (e.2 = 14 ∨ e.2 = 18)) := by
      rintro ⟨he1, he2 | he2⟩
      · have hne10 : e.1 ≠ 10 := fun eq => hne1 (Prod.ext eq he2)
        have ha1 : anc e.1 = 1 := by
          have : ∀ v ∈ TreeChart.parents, v < 14 → anc v = 1 := by decide
          exact this e.1 (TreeChart.mem_parents_iff.mpr ⟨hv.1, by omega⟩) he1
        exact H.no_second_edge_to_l3_of_b3_zero hT₂ h1 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) hv.1 (by omega) (by decide) ha1 hne10.symm h1014 (he2 ▸ hv.2.2.2) hb3_f1
      · have hneu : e.1 ≠ u := fun eq => hne2 (Prod.ext eq he2)
        have ha1 : anc e.1 = 1 := by
          have : ∀ v ∈ TreeChart.parents, v < 14 → anc v = 1 := by decide
          exact this e.1 (TreeChart.mem_parents_iff.mpr ⟨hv.1, by omega⟩) he1
        have hau : anc u = 1 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu_mem
          rcases hu_mem with h | h | h <;> rw [h] <;> decide
        have hu_r : 10 ≤ u ∧ u < 22 := by simp at hu_mem; omega
        exact H.no_second_edge_to_l3_of_b3_zero hT₂ h1 (by decide) (by decide) (by decide) (by decide) (by decide)
          hu_r.1 hu_r.2 hv.1 (by omega) hau ha1 hneu.symm hu18 (he2 ▸ hv.2.2.2) hb3_f1
    have hfin : ∀ a ∈ TreeChart.parents, ∀ b ∈ TreeChart.parents, a < b →
        ¬(a < 14 ∧ b < 14) → ¬(a < 14 ∧ (b = 14 ∨ b = 18)) → (a, b) ∈ allHorT3_41 := by decide +kernel
    exact hfin e.1 (TreeChart.mem_parents_iff.mpr ⟨hv.1, by omega⟩)
      e.2 (TreeChart.mem_parents_iff.mpr ⟨by omega, hv.2.2.1⟩) hv.2.1 hnoA hno1418
  classical
  let extraHor : List (ℕ × ℕ) := allHorT3_41.filter fun e => decide (G.Adj (f₂ e.1) (f₂ e.2))
  have hex_sub : extraHor.Sublist allHorT3_41 := List.filter_sublist
  have hex_nd : extraHor.Nodup := allHorT3_41_nodup.filter _
  have h1014_nm : (10, 14) ∉ extraHor := fun hm => (by decide : (10, 14) ∉ allHorT3_41) (hex_sub.subset hm)
  have hu18_nm : (u, 18) ∉ extraHor := fun hm => by
    have : ∀ v ∈ [10, 11, 12], (v, 18) ∉ allHorT3_41 := by decide
    exact this u hu_mem (hex_sub.subset hm)
  have hpair_ne : (10, 14) ≠ (u, 18) := by intro e; have := congrArg Prod.snd e; omega
  have hall_v : ∀ e ∈ allHorT3_41, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 := by decide +kernel
  have hu_lt18 : 10 ≤ u ∧ u < 18 := by simp at hu_mem; omega
  have hhor_iff : ∀ e, e ∈ hor₂ ↔ e ∈ ((10, 14) :: (u, 18) :: extraHor) := by
    intro e; simp only [List.mem_cons, extraHor, List.mem_filter, decide_eq_true_eq]
    constructor
    · intro hm
      by_cases h10 : e = (10, 14)
      · exact Or.inl h10
      · by_cases hu' : e = (u, 18)
        · exact Or.inr (Or.inl hu')
        · exact Or.inr (Or.inr ⟨hhor_in e hm h10 hu', (hhor_v e hm).2.2.2⟩)
    · rintro (rfl | rfl | ⟨hm, hadj⟩)
      · exact hhor_all 10 14 (by decide) (by decide) (by decide) h1014
      · exact hhor_all u 18 hu_lt18.1 hu_lt18.2 (by decide) hu18
      · have hv := hall_v e hm; exact hhor_all e.1 e.2 hv.1 hv.2.1 hv.2.2 hadj
  have hhor_card_eq : hor₂.length = extraHor.length + 2 := by
    have hnd2 : ((10, 14) :: (u, 18) :: extraHor).Nodup :=
      List.nodup_cons.mpr ⟨by simp [hpair_ne, h1014_nm], List.nodup_cons.mpr ⟨hu18_nm, hex_nd⟩⟩
    have hs : hor₂.toFinset = ((10, 14) :: (u, 18) :: extraHor).toFinset := by
      ext e; simp only [List.mem_toFinset, hhor_iff]
    have c1 := List.toFinset_card_of_nodup hhor_nd; have c2 := List.toFinset_card_of_nodup hnd2
    rw [hs] at c1; simp only [List.length_cons] at c2; omega
  -- Folds: none in branch `1` (`hb3_f1 = 0`), no disjoint folds, `fc[2] ≤ 2`, `fc[3] ≤ 2`!
  have hnd_f : hasDisjointFoldsTree (rlist₂.map Prod.snd) = false :=
    H.hasDisjointFoldsTree_eq_false hT₂ hr_nd fun t ht =>
      let hv := hr_v t ht; ⟨hv.1, hv.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2⟩
  have hr_sub_bc : (rlist₂.map Prod.snd).Sublist foldsBC := by
    refine sublist_foldsBC_of_41 hr_sub fun e he ha1 => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
    have hv := hr_v t ht
    have hs := H.one_le_surplus_of_fold hT₂ b2 hb3 hv.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1
      hv.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2
    rw [ha1] at hs; omega
  have hdeg₂ : ∀ l, 10 ≤ l → l < 22 → G.degree (f₂ l) = 3 + excessOf [(14, 1), (18, 2)] l := by
    intro l hl1 hl2
    by_cases e14 : l = 14
    · subst e14; rw [hf2_14, H.dh]; decide
    · by_cases e18 : l = 18
      · subst e18; rw [hf2_18, H.dk]; decide
      · have nh : f₂ l ≠ h := fun e => e14 (hT₂.inj l hl2 14 (by decide) (e.trans hf2_14.symm))
        have nk : f₂ l ≠ k := fun e => e18 (hT₂.inj l hl2 18 (by decide) (e.trans hf2_18.symm))
        rw [H.cubic _ nh nk]; simp [excessOf, Ne.symm e14, Ne.symm e18]
  have hfeas₂ : isFeas [(14, 1), (18, 2)] ((10, 14) :: (u, 18) :: extraHor) (rlist₂.map Prod.snd) = true := by
    have hnd2 : ((10, 14) :: (u, 18) :: extraHor).Nodup :=
      List.nodup_cons.mpr ⟨by simp [hpair_ne, h1014_nm], List.nodup_cons.mpr ⟨hu18_nm, hex_nd⟩⟩
    have hv2 : ∀ e ∈ ((10, 14) :: (u, 18) :: extraHor), 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 ∧ G.Adj (f₂ e.1) (f₂ e.2) :=
      fun e he => hhor_v e ((hhor_iff e).mpr he)
    exact MixedHub43.isFeas_of_tree hT₂ hdeg₂ hnd2 hv2 hr_nd
      (fun t ht => let hv := hr_v t ht; ⟨hv.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2⟩)
  -- Shared dispatcher once `(code, s ∈ orbitsT3)` is obtained!
  have dispatch : ∀ (code : ℕ) (s : T3Spec),
      fullAut code 14 = 14 → fullAut code 18 = 18 → s ∈ orbitsT3 →
      mapsEdgeSet (fullAut code) s.1 ((10, 14) :: (u, 18) :: extraHor) = true →
      mapsEdgeSet (fullAut code) s.2 (rlist₂.map Prod.snd) = true → False := by
    intro code s hfix14 hfix18 hs_mem hs_hm hs_fm
    obtain ⟨hsh_nd, hsh_v, hsf_nd, hsf_v, hsn⟩ := orbitsT3_spec hs_mem
    have hσ := isAut_fullAut code
    have hT₃ := hT₂.comp hσ
    have hfh₃ : (f₂ ∘ fullAut code) 14 = h := by change f₂ (fullAut code 14) = h; rw [hfix14, hf2_14]
    have hfk₃ : (f₂ ∘ fullAut code) 18 = k := by change f₂ (fullAut code 18) = k; rw [hfix18, hf2_18]
    obtain ⟨hhor3_adj, hhor3_all⟩ := MixedHub43.horiz_transfer hT₂ hσ hs_hm hsh_v
      (fun d hd => (hhor_v d ((hhor_iff d).mpr hd)).2.2.2)
      (fun a b ha hab hb hadj => (hhor_iff (a, b)).mp (hhor_all a b ha hab hb hadj))
    obtain ⟨rlist₃, hsnd₃, hnd₃, hv₃, hall₃⟩ := MixedHub43.fold_transfer hT₂ hσ hsf_v hr_nd
      (fun t ht => let hv := hr_v t ht; ⟨hv.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2⟩)
      hr_all hs_fm hsf_nd H.no4
    have hdeg₃ : ∀ l, 10 ≤ l → l < 22 → G.degree ((f₂ ∘ fullAut code) l) = 3 + excessOf [(14, 1), (18, 2)] l := by
      intro l hl1 hl2
      by_cases e14 : l = 14
      · subst e14; rw [hfh₃, H.dh]; decide
      · by_cases e18 : l = 18
        · subst e18; rw [hfk₃, H.dk]; decide
        · have nh : (f₂ ∘ fullAut code) l ≠ h := fun e => e14 (hT₃.inj l hl2 14 (by decide) (e.trans hfh₃.symm))
          have nk : (f₂ ∘ fullAut code) l ≠ k := fun e => e18 (hT₃.inj l hl2 18 (by decide) (e.trans hfk₃.symm))
          rw [H.cubic _ nh nk]; simp [excessOf, Ne.symm e14, Ne.symm e18]
    obtain ⟨-, g, hgtree, hEr, hE, hCl, hfar, -⟩ := TreeChart.exists_labels hc hT₃
      (n := 41) (near := [(14, 1), (18, 2)]) (hor := s.1) (rlist := rlist₃)
      hdeg₃ hsh_nd hsh_v hhor3_adj hhor3_all hnd₃ hv₃
      (fun r' dr' => nbrAt_le_two_of_tree hc hT₃ H.no4 H.no8 dr') hall₃
      (by rw [show rlist₃.length = s.2.length by rw [← List.length_map Prod.snd, hsnd₃], hsnd₃]; exact hsn)
    rw [hsnd₃] at hEr hE hCl
    exact H.false_of_chart_labels_init0 g hEr hE hCl hfar (by decide) (by decide)
      ((hgtree 14 (by decide)).trans hfh₃) ((hgtree 18 (by decide)).trans hfk₃) (refuted_t3 s hs_mem)
  have hget_hor : ∀ e ∈ allHorT3_41, allHorT3_41.getD (allHorT3_41.idxOf e) (10, 15) = e := fun e he => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_idxOf he]; rfl
  -- `2 * extraHor.length + rlist₂.length = 4`, so `extraHor.length ∈ {0, 1, 2}`!
  have hsum4 : 2 * extraHor.length + rlist₂.length = 4 := by omega
  by_cases h0 : extraHor.length = 0
  · -- **Subcase `(0, 4)`** (`2` folds in branch `2`, `2` folds in branch `3`)
    have hex_nil : extraHor = [] := List.eq_nil_of_length_eq_zero h0
    have hr4 : rlist₂.length = 4 := by omega
    match hrl : rlist₂, hr4 with
    | [t₁, t₂, t₃, t₄], _ =>
      rw [hex_nil] at hfeas₂
      have hsub4 : [t₁.2, t₂.2, t₃.2, t₄.2].Sublist foldsBC := by simpa using hr_sub_bc
      have hfc2 := foldCountTree_le_two hr_sub hnd_f 2
      have hfc3 := foldCountTree_le_two hr_sub hnd_f 3
      have hsplit : anc t₁.2.1 = 2 ∧ anc t₂.2.1 = 2 ∧ anc t₃.2.1 = 3 ∧ anc t₄.2.1 = 3 := by
        have hfin : ∀ xs ∈ foldsBC.sublists, xs.length = 4 →
            foldCountTree xs 2 ≤ 2 → foldCountTree xs 3 ≤ 2 →
            anc (xs.getD 0 (14, 16)).1 = 2 ∧ anc (xs.getD 1 (14, 16)).1 = 2 ∧
            anc (xs.getD 2 (14, 16)).1 = 3 ∧ anc (xs.getD 3 (14, 16)).1 = 3 := by decide +kernel
        simpa [hrl] using hfin [t₁.2, t₂.2, t₃.2, t₄.2] (List.mem_sublists.mpr hsub4) rfl
          (by simpa [hrl] using hfc2) (by simpa [hrl] using hfc3)
      have hsubB : [t₁.2, t₂.2].Sublist foldsB :=
        sublist_foldsB_of_bc
          ((List.Sublist.cons_cons t₁.2 (List.Sublist.cons_cons t₂.2 (List.nil_sublist [t₃.2, t₄.2]))).trans hsub4)
          (fun e he => by simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> tauto)
      have hsubC : [t₃.2, t₄.2].Sublist foldsC :=
        sublist_foldsC_of_bc
          ((List.Sublist.cons t₁.2 (List.Sublist.cons t₂.2 (List.Sublist.refl [t₃.2, t₄.2]))).trans hsub4)
          (fun e he => by simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> tauto)
      have mb1 : t₁.2 ∈ foldsB := hsubB.subset (by simp); have mb2 : t₂.2 ∈ foldsB := hsubB.subset (by simp)
      have mc1 : t₃.2 ∈ foldsC := hsubC.subset (by simp); have mc2 : t₄.2 ∈ foldsC := hsubC.subset (by simp)
      have hbb := sublist_idx_lt_t3 foldsB_nodup_41 hsubB
      have hcc := sublist_idx_lt_t3 foldsC_nodup_41 hsubC
      have hbj : foldsB.idxOf t₂.2 < 4 := foldsB_len_41 ▸ List.idxOf_lt_length_of_mem mb2
      have hcj : foldsC.idxOf t₄.2 < 4 := foldsC_len_41 ▸ List.idxOf_lt_length_of_mem mc2
      set bi := foldsB.idxOf t₁.2; set bj := foldsB.idxOf t₂.2
      set ci := foldsC.idxOf t₃.2; set cj := foldsC.idxOf t₄.2
      have hgb1 : foldsB.getD bi (14, 16) = t₁.2 := by rw [List.getD_eq_getElem?_getD, List.getElem?_idxOf mb1]; rfl
      have hgb2 : foldsB.getD bj (14, 16) = t₂.2 := by rw [List.getD_eq_getElem?_getD, List.getElem?_idxOf mb2]; rfl
      have hgc1 : foldsC.getD ci (18, 20) = t₃.2 := by rw [List.getD_eq_getElem?_getD, List.getElem?_idxOf mc1]; rfl
      have hgc2 : foldsC.getD cj (18, 20) = t₄.2 := by rw [List.getD_eq_getElem?_getD, List.getElem?_idxOf mc2]; rfl
      have hok := lookupT3_0h4f_ok u bi bj ci cj hu_mem (by omega) hbj hbb (by omega) hcj hcc
        (by rw [hgb1, hgb2, hgc1, hgc2]; simpa using hnd_f)
        (by rw [hgb1, hgb2, hgc1, hgc2]; simpa using hfeas₂)
      rw [hgb1, hgb2, hgc1, hgc2] at hok
      set r := lookupT3_0h4f u bi bj ci cj
      exact dispatch r.1.1 r.2 hok.2.1 hok.2.2.1 hok.2.2.2.1 (by rw [hex_nil]; exact hok.2.2.2.2.1)
        (by simpa using hok.2.2.2.2.2)
  · by_cases h1e : extraHor.length = 1
    · -- **Subcase `(1, 2)`**
      have hr2 : rlist₂.length = 2 := by omega
      match hxl : extraHor, h1e, hrl : rlist₂, hr2 with
      | [e₁], _, [t₁, t₂], _ =>
        have me1 : e₁ ∈ allHorT3_41 := hex_sub.subset (by simp)
        have hei : allHorT3_41.idxOf e₁ < 52 := allHorT3_41_len ▸ List.idxOf_lt_length_of_mem me1
        have hsub2 : [t₁.2, t₂.2].Sublist foldsBC := by simpa using hr_sub_bc
        have m1 : t₁.2 ∈ foldsBC := hsub2.subset (by simp); have m2 : t₂.2 ∈ foldsBC := hsub2.subset (by simp)
        have h12 := sublist_idx_lt_t3 foldsBC_nodup_41 hsub2
        have hj8 : foldsBC.idxOf t₂.2 < 8 := foldsBC_len_41 ▸ List.idxOf_lt_length_of_mem m2
        set ei := allHorT3_41.idxOf e₁; set i := foldsBC.idxOf t₁.2; set j := foldsBC.idxOf t₂.2
        have hge := hget_hor e₁ me1
        have hgi : foldsBC.getD i (14, 16) = t₁.2 := by rw [List.getD_eq_getElem?_getD, List.getElem?_idxOf m1]; rfl
        have hgj : foldsBC.getD j (14, 16) = t₂.2 := by rw [List.getD_eq_getElem?_getD, List.getElem?_idxOf m2]; rfl
        have hok := lookupT3_1h2f_ok u ei i j hu_mem hei (by omega) hj8 h12
          (by rw [hgi, hgj]; simpa using hnd_f)
          (by rw [hge, hgi, hgj]; simpa using hfeas₂)
        rw [hge, hgi, hgj] at hok
        set r := lookupT3_1h2f u ei i j
        exact dispatch r.1.1 r.2 hok.2.1 hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2.1 (by simpa using hok.2.2.2.2.2)
    · -- **Subcase `(2, 0)`**
      have h2e : extraHor.length = 2 := by omega
      have hr0 : rlist₂.length = 0 := by omega
      have hr_nil : rlist₂ = [] := List.eq_nil_of_length_eq_zero hr0
      match hxl : extraHor, h2e with
      | [e₁, e₂], _ =>
        rw [hr_nil] at hfeas₂
        have me1 : e₁ ∈ allHorT3_41 := hex_sub.subset (by simp)
        have me2 : e₂ ∈ allHorT3_41 := hex_sub.subset (by simp)
        have h12 := sublist_idx_lt_t3 allHorT3_41_nodup hex_sub
        have hej : allHorT3_41.idxOf e₂ < 52 := allHorT3_41_len ▸ List.idxOf_lt_length_of_mem me2
        set ei := allHorT3_41.idxOf e₁; set ej := allHorT3_41.idxOf e₂
        have hge1 := hget_hor e₁ me1; have hge2 := hget_hor e₂ me2
        have hok := lookupT3_2h0f_ok u ei ej hu_mem (by omega) hej h12
          (by rw [hge1, hge2]; simpa using hfeas₂)
        rw [hge1, hge2] at hok
        set r := lookupT3_2h0f u ei ej
        exact dispatch r.1.1 r.2 hok.2.1 hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2.1
          (by simp [hr_nil, hok.2.2.2.2.2, mapsEdgeSet])

end Hyp

end MathProofs.ErdosGyarfas.DiameterFour.MixedHub41
