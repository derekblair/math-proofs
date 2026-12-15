import MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.Basic
import MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.NormalizeT3_A
import MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.NormalizeT3_B

/-!
# Mixed hubs at order 43: Step 9 (`b₃ = 0, t = 3`)

Assuming `no_t0`, `no_a2`, `no_b3`, and `no_t2`, no W-root `x` has `surplus G x 3 = 0` and
`t(x) = 3` (`Hyp.no_b3_eq_0_t3`). At such an `x`:
* `h` and `k` lie in distinct branches (`no_t3_same_branch`);
* the third branch root is a W-vertex, so it sees `h` at distance `3`
  (`dist_h_eq_three_of_no_t0_no_t2`), normalizing to `h = f 14`, `k = f 18`, and fixed edge
  `(10, 14)`;
* branch `1` contains no internal layer-three horizontal edge (`no_l3_edge_in_w_branch`) and no
  rim fold (`no_fold_in_w_branch`);
* the three remaining subcases `(1h, 4f)`, `(2h, 2f)`, and `(3h, 0f)` normalize via
  `NormalizeT3_A` / `NormalizeT3_B` to the `1,209` orbits in `CertsT3.refuted_t3`.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub43

open SimpleGraph Finset RootedTree TreeChart Defs CertsT3 NormalizeT3_A NormalizeT3_B

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def leafBitsOf3 (b off : ℕ) : ℕ :=
  let s := off / 2
  let l0 := off % 2
  (s <<< (3 * b)) ||| (l0 <<< (3 * b + 1 + s))

private def normT3Init (u lh lk : ℕ) : ℕ :=
  let b1 := (u - 10) / 4
  let b2 := (lh - 10) / 4
  let p := match b1, b2 with
    | 0, 1 => 0 | 1, 0 => 1 | 0, 2 => 2 | 1, 2 => 3 | 2, 0 => 4 | _, _ => 5
  512 * p + (leafBitsOf3 0 ((u - 10) % 4) ||| leafBitsOf3 1 ((lh - 10) % 4) ||| leafBitsOf3 2 ((lk - 10) % 4))

private theorem normT3Init_ok : ∀ u ∈ TreeChart.parents, ∀ lh ∈ TreeChart.parents, ∀ lk ∈ TreeChart.parents,
    anc u ≠ anc lh → anc u ≠ anc lk → anc lh ≠ anc lk →
    fullAut (normT3Init u lh lk) 10 = u ∧
    fullAut (normT3Init u lh lk) 14 = lh ∧
    fullAut (normT3Init u lh lk) 18 = lk := by decide +kernel

private theorem allHorT3_nodup : allHorT3.Nodup := by decide +kernel
private theorem allHorT3_len : allHorT3.length = 61 := by decide +kernel
private theorem foldsBC_nodup : foldsBC.Nodup := by decide +kernel
private theorem foldsBC_len : foldsBC.length = 8 := by decide +kernel

private def checkSpec (s : T3Spec) : Bool :=
  s.1.Nodup && (s.1.all fun e => 10 ≤ e.1 && e.1 < e.2 && e.2 < 22) &&
  s.2.Nodup && (s.2.all fun e => 10 ≤ e.1 && e.1 < e.2 && e.2 < 22 && anc e.1 == anc e.2) &&
  (22 + s.2.length + (TreeChart.freshSlots [(14, 1), (18, 2)] s.1 s.2).length == 43)

private theorem orbitsT3_check_base : CertsT3_Base.orbits.all checkSpec = true := by decide +kernel
private theorem orbitsT3_check_00 : CertsT3_00.orbits.all checkSpec = true := by decide +kernel
private theorem orbitsT3_check_01 : CertsT3_01.orbits.all checkSpec = true := by decide +kernel

private theorem orbitsT3_spec {s : T3Spec} (hs : s ∈ orbitsT3) :
    s.1.Nodup ∧ (∀ e ∈ s.1, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22) ∧
    s.2.Nodup ∧ (∀ e ∈ s.2, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 ∧ anc e.1 = anc e.2) ∧
    22 + s.2.length + (TreeChart.freshSlots [(14, 1), (18, 2)] s.1 s.2).length = 43 := by
  have hchk : checkSpec s = true := by
    simp only [orbitsT3, List.mem_append] at hs
    rcases hs with (h | h) | h
    · exact List.all_eq_true.mp orbitsT3_check_base s h
    · exact List.all_eq_true.mp orbitsT3_check_00 s h
    · exact List.all_eq_true.mp orbitsT3_check_01 s h
  unfold checkSpec at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hchk
  exact ⟨hchk.1.1.1.1, fun e he => let h := hchk.1.1.1.2 e he; ⟨h.1.1, h.1.2, h.2⟩,
    hchk.1.1.2, fun e he => let h := hchk.1.2 e he; ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩, hchk.2⟩

private theorem sublist_idx_lt {α : Type*} [DecidableEq α] {xs : List α} (hnd : xs.Nodup)
    {a b : α} (hsub : [a, b].Sublist xs) : xs.idxOf a < xs.idxOf b := by
  induction xs with
  | nil => cases hsub
  | cons z zs ih =>
    have ⟨hz, hnd'⟩ := List.nodup_cons.mp hnd
    cases hsub with
    | cons _ h =>
      have ha : a ∈ zs := h.subset (by simp)
      have hb : b ∈ zs := h.subset (by simp)
      have haz : z ≠ a := fun e => hz (e ▸ ha)
      have hbz : z ≠ b := fun e => hz (e ▸ hb)
      simp only [List.idxOf_cons_ne _ haz, List.idxOf_cons_ne _ hbz]
      exact Nat.succ_lt_succ (ih hnd' h)
    | cons_cons _ h =>
      have hb : b ∈ zs := h.subset (by simp)
      have hab : a ≠ b := fun e => hz (e ▸ hb)
      simp only [List.idxOf_cons_self, List.idxOf_cons_ne _ hab]
      exact Nat.zero_lt_succ _

private theorem sublist_foldsBC_of {fs : List (ℕ × ℕ)} (hsub : fs.Sublist validFolds)
    (hbc : ∀ e ∈ fs, anc e.1 ≠ 1) : fs.Sublist foldsBC := by
  have heq : validFolds = [(10, 12), (10, 13), (11, 12), (11, 13)] ++ foldsBC := by decide
  rw [heq] at hsub
  have hdisj : ∀ e ∈ [(10, 12), (10, 13), (11, 12), (11, 13)], e ∉ fs := by
    intro e he hmem
    have ha1 : anc e.1 = 1 := by
      have : ∀ p ∈ [(10, 12), (10, 13), (11, 12), (11, 13)], anc p.1 = 1 := by decide
      exact this e he
    exact hbc e hmem ha1
  have haux : ∀ (pre suf l : List (ℕ × ℕ)), l.Sublist (pre ++ suf) →
      (∀ e ∈ pre, e ∉ l) → l.Sublist suf := by
    intro pre; induction pre with
    | nil => intro suf l h _; simpa using h
    | cons x xs ih =>
      intro suf l h hd
      simp only [List.cons_append] at h
      cases h with
      | cons _ h' => exact ih suf l h' (fun e he => hd e (List.mem_cons_of_mem x he))
      | cons_cons _ _ => exact absurd List.mem_cons_self (hd x List.mem_cons_self)
  exact haux _ _ fs hsub hdisj

variable {h k : V}

namespace Hyp

variable (H : Hyp G h k)
include H

/-- **Step 9 (`b₃ = 0, t = 3`).** Assuming `no_t0`, `no_a2`, `no_b3`, and `no_t2`, no W-root has
`b₃ = 0` and `t = 3`. -/
theorem no_b3_eq_0_t3
    (no_t0 : ∀ w : V, 3 ≤ G.dist h w → 3 ≤ G.dist k w →
      1 ≤ ∑ u ∈ layer G w 3, (G.degree u - 3))
    (no_a2 : ∀ w : V, 3 ≤ G.dist h w → 3 ≤ G.dist k w → horiz G w 2 = 0)
    (no_b3 : ∀ w : V, 3 ≤ G.dist h w → 3 ≤ G.dist k w → surplus G w 3 = 0)
    (no_t2 : ∀ w : V, 3 ≤ G.dist h w → 3 ≤ G.dist k w →
      ∑ u ∈ layer G w 3, (G.degree u - 3) ≠ 2)
    {x : V} (hx : 3 ≤ G.dist h x) (hx' : 3 ≤ G.dist k x)
    (hb3 : surplus G x 3 = 0) (ht3 : ∑ u ∈ layer G x 3, (G.degree u - 3) = 3) : False := by
  have hc := H.conn
  have hid := H.identity hx hx'
  have ha2 := no_a2 x hx hx'
  have h1 : horiz G x 1 = 0 := by omega
  have b2 : surplus G x 2 = 0 := by omega
  rw [ht3] at hid
  rw [H.excess_eq x] at ht3
  have dxh : G.dist x h = 3 := by
    by_contra h'; by_cases hk : G.dist x k = 3 <;> simp [h', hk] at ht3
  have dxk : G.dist x k = 3 := by
    by_contra h'; by_cases hh : G.dist x h = 3 <;> simp [hh, h'] at ht3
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
  have wbh : 3 ≤ G.dist h (f₀ br) := hfh ▸ H.dist_ge_three_of_anc_ne hT₀ h1 hbr.1 hbr.2.1 hlh1 hlh2 hbr.2.2.1
  have wbk : 3 ≤ G.dist k (f₀ br) := hfk ▸ H.dist_ge_three_of_anc_ne hT₀ h1 hbr.1 hbr.2.1 hlk1 hlk2 hbr.2.2.2
  have dbr_h : G.dist (f₀ br) (f₀ lh) = 3 :=
    hfh.symm ▸ H.dist_h_eq_three_of_no_t0_no_t2 no_t0 no_t2 wbh wbk
  obtain ⟨u, hu1, hu2, hau, huh⟩ := exists_horiz_of_dist_three hc hT₀ h1 ha2 hbr.1 hbr.2.1 hlh1 hlh2 dbr_h
  -- Normalize `(u, lh, lk) ↦ (10, 14, 18)`.
  set c₀ := normT3Init u lh lk
  have hσ₀ := isAut_fullAut c₀
  have hT₁ := hT₀.comp hσ₀
  have hinit := normT3Init_ok u (TreeChart.mem_parents_iff.mpr ⟨hu1, hu2⟩)
    lh (TreeChart.mem_parents_iff.mpr ⟨hlh1, hlh2⟩)
    lk (TreeChart.mem_parents_iff.mpr ⟨hlk1, hlk2⟩)
    (by omega) (by omega) hanc_ne
  set f₁ := f₀ ∘ fullAut c₀
  have hf1_14 : f₁ 14 = h := (congrArg f₀ hinit.2.1).trans hfh
  have hf1_18 : f₁ 18 = k := (congrArg f₀ hinit.2.2).trans hfk
  have h1014 : G.Adj (f₁ 10) (f₁ 14) := by
    change G.Adj (f₀ (fullAut c₀ 10)) (f₀ (fullAut c₀ 14))
    rw [hinit.1, hinit.2.1]; exact huh
  have wf1_h : 3 ≤ G.dist h (f₁ 1) :=
    hf1_14 ▸ H.dist_ge_three_of_anc_ne hT₁ h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have wf1_k : 3 ≤ G.dist k (f₁ 1) :=
    hf1_18 ▸ H.dist_ge_three_of_anc_ne hT₁ h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  -- Extract horizontal edges and rim folds on `f₁`.
  obtain ⟨hor₁, -, hhor_nd, hhor_len, hhor_v, hhor_all⟩ := horiz_extract_tree hc hT₁
  obtain ⟨rlist₁, hr_sub, hr_nd, hr_len, hr_v, hr_all⟩ := fold_extract_tree hc hT₁ H.no4 H.no8
  -- No horizontal edge lies inside branch `1`; hence every `e ∈ hor₁` other than `(10, 14)` lies in `allHorT3`.
  have hhor_in_t3 : ∀ e ∈ hor₁, e ≠ (10, 14) → e ∈ allHorT3 := by
    intro e he hne
    have hv := hhor_v e he
    have hno_b1 : ¬(anc e.1 = 1 ∧ anc e.2 = 1) := by
      rintro ⟨ha1, ha2'⟩
      have ha12 : anc e.1 = anc e.2 := ha1.trans ha2'.symm
      exact H.no_l3_edge_in_w_branch no_a2 hT₁ hv.1 hv.2.1 hv.2.2.1 ha12 hv.2.2.2
        (ha1 ▸ wf1_h) (ha1 ▸ wf1_k)
    have hfin : ∀ a ∈ TreeChart.parents, ∀ b ∈ TreeChart.parents, a < b →
        (a, b) ≠ (10, 14) → ¬(anc a = 1 ∧ anc b = 1) → (a, b) ∈ allHorT3 := by decide +kernel
    exact hfin e.1 (TreeChart.mem_parents_iff.mpr ⟨hv.1, by omega⟩)
      e.2 (TreeChart.mem_parents_iff.mpr ⟨by omega, hv.2.2.1⟩) hv.2.1 hne hno_b1
  -- Build sorted `extraHor ⊆ allHorT3` matching `hor₁ \ {(10, 14)}`!
  classical
  let extraHor : List (ℕ × ℕ) := allHorT3.filter fun e => decide (G.Adj (f₁ e.1) (f₁ e.2))
  have hex_sub : extraHor.Sublist allHorT3 := List.filter_sublist
  have hex_nd : extraHor.Nodup := allHorT3_nodup.filter _
  have h1014_nmem : (10, 14) ∉ extraHor := fun hm =>
    (by decide : (10, 14) ∉ allHorT3) (hex_sub.subset hm)
  have hallHorT3_v : ∀ e ∈ allHorT3, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 := by decide +kernel
  have hhor_iff : ∀ e, e ∈ hor₁ ↔ e ∈ ((10, 14) :: extraHor) := by
    intro e
    simp only [List.mem_cons, extraHor, List.mem_filter, decide_eq_true_eq]
    constructor
    · intro hm
      by_cases h10 : e = (10, 14)
      · exact Or.inl h10
      · exact Or.inr ⟨hhor_in_t3 e hm h10, (hhor_v e hm).2.2.2⟩
    · rintro (rfl | ⟨hm, hadj⟩)
      · exact hhor_all 10 14 (by decide) (by decide) (by decide) h1014
      · have hv := hallHorT3_v e hm
        exact hhor_all e.1 e.2 hv.1 hv.2.1 hv.2.2 hadj
  have hhor_card_eq : hor₁.length = extraHor.length + 1 := by
    have hnd2 : ((10, 14) :: extraHor).Nodup := List.nodup_cons.mpr ⟨h1014_nmem, hex_nd⟩
    have hs : hor₁.toFinset = ((10, 14) :: extraHor).toFinset := by
      ext e; simp only [List.mem_toFinset, hhor_iff]
    have c1 := List.toFinset_card_of_nodup hhor_nd
    have c2 := List.toFinset_card_of_nodup hnd2
    rw [hs] at c1; simp only [List.length_cons] at c2; omega
  -- No rim fold lies in branch `1`; hence `rlist₁.map Prod.snd` is a sublist of `foldsBC`!
  have hr_sub_bc : (rlist₁.map Prod.snd).Sublist foldsBC := by
    refine sublist_foldsBC_of hr_sub fun e he ha1 => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
    have hv := hr_v t ht
    exact H.no_fold_in_w_branch no_b3 hT₁ b2 hb3 hv.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1
      hv.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2 (ha1 ▸ wf1_h) (ha1 ▸ wf1_k)
  have hdeg₁ : ∀ l, 10 ≤ l → l < 22 → G.degree (f₁ l) = 3 + excessOf [(14, 1), (18, 2)] l := by
    intro l hl1 hl2
    by_cases e14 : l = 14
    · subst e14; rw [hf1_14, H.dh]; decide
    · by_cases e18 : l = 18
      · subst e18; rw [hf1_18, H.dk]; decide
      · have nh : f₁ l ≠ h := fun e => e14 (hT₁.inj l hl2 14 (by decide) (e.trans hf1_14.symm))
        have nk : f₁ l ≠ k := fun e => e18 (hT₁.inj l hl2 18 (by decide) (e.trans hf1_18.symm))
        rw [H.cubic _ nh nk]; simp [excessOf, Ne.symm e14, Ne.symm e18]
  have hfeas₁ : isFeas [(14, 1), (18, 2)] ((10, 14) :: extraHor) (rlist₁.map Prod.snd) = true := by
    have hnd2 : ((10, 14) :: extraHor).Nodup := List.nodup_cons.mpr ⟨h1014_nmem, hex_nd⟩
    have hv2 : ∀ e ∈ ((10, 14) :: extraHor), 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 ∧ G.Adj (f₁ e.1) (f₁ e.2) :=
      fun e he => hhor_v e ((hhor_iff e).mpr he)
    exact isFeas_of_tree hT₁ hdeg₁ hnd2 hv2 hr_nd
      (fun t ht => let hv := hr_v t ht; ⟨hv.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2⟩)
  -- Shared dispatcher once `(code < 512, spec ∈ orbitsT3)` is obtained!
  have dispatch : ∀ (code : ℕ) (s : T3Spec),
      fullAut code 14 = 14 → fullAut code 18 = 18 → s ∈ orbitsT3 →
      mapsEdgeSet (fullAut code) s.1 ((10, 14) :: extraHor) = true →
      mapsEdgeSet (fullAut code) s.2 (rlist₁.map Prod.snd) = true → False := by
    intro code s hfix14 hfix18 hs_mem hs_hm hs_fm
    obtain ⟨hsh_nd, hsh_v, hsf_nd, hsf_v, hsn⟩ := orbitsT3_spec hs_mem
    have hσ := isAut_fullAut code
    have hT₂ := hT₁.comp hσ
    have hfh₂ : (f₁ ∘ fullAut code) 14 = h := by change f₁ (fullAut code 14) = h; rw [hfix14, hf1_14]
    have hfk₂ : (f₁ ∘ fullAut code) 18 = k := by change f₁ (fullAut code 18) = k; rw [hfix18, hf1_18]
    obtain ⟨hhor2_adj, hhor2_all⟩ := horiz_transfer hT₁ hσ hs_hm hsh_v
      (fun d hd => (hhor_v d ((hhor_iff d).mpr hd)).2.2.2)
      (fun a b ha hab hb hadj => (hhor_iff (a, b)).mp (hhor_all a b ha hab hb hadj))
    obtain ⟨rlist₂, hsnd₂, hnd₂, hv₂, hall₂⟩ := fold_transfer hT₁ hσ hsf_v hr_nd
      (fun t ht => let hv := hr_v t ht; ⟨hv.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2⟩)
      hr_all hs_fm hsf_nd H.no4
    have hdeg₂ : ∀ l, 10 ≤ l → l < 22 → G.degree ((f₁ ∘ fullAut code) l) = 3 + excessOf [(14, 1), (18, 2)] l := by
      intro l hl1 hl2
      by_cases e14 : l = 14
      · subst e14; rw [hfh₂, H.dh]; decide
      · by_cases e18 : l = 18
        · subst e18; rw [hfk₂, H.dk]; decide
        · have nh : (f₁ ∘ fullAut code) l ≠ h := fun e => e14 (hT₂.inj l hl2 14 (by decide) (e.trans hfh₂.symm))
          have nk : (f₁ ∘ fullAut code) l ≠ k := fun e => e18 (hT₂.inj l hl2 18 (by decide) (e.trans hfk₂.symm))
          rw [H.cubic _ nh nk]; simp [excessOf, Ne.symm e14, Ne.symm e18]
    obtain ⟨-, g, hgtree, hErange, hE, hCl, hfar, -⟩ := TreeChart.exists_labels hc hT₂
      (n := 43) (near := [(14, 1), (18, 2)]) (hor := s.1) (rlist := rlist₂)
      hdeg₂ hsh_nd hsh_v hhor2_adj hhor2_all hnd₂ hv₂
      (fun r' dr' => nbrAt_le_two_of_tree hc hT₂ H.no4 H.no8 dr') hall₂
      (by rw [show rlist₂.length = s.2.length by rw [← List.length_map Prod.snd, hsnd₂], hsnd₂]; exact hsn)
    rw [hsnd₂] at hErange hE hCl
    exact H.false_of_chart_labels_init0 g hErange hE hCl hfar (by decide) (by decide)
      ((hgtree 14 (by decide)).trans hfh₂) ((hgtree 18 (by decide)).trans hfk₂) (refuted_t3 s hs_mem)
  -- Helper for `getD (idxOf e)` on `allHorT3` and `foldsBC`:
  have hget_hor : ∀ e ∈ allHorT3, allHorT3.getD (allHorT3.idxOf e) (10, 11) = e := fun e he => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_idxOf he]; rfl
  have hget_bc : ∀ e ∈ foldsBC, foldsBC.getD (foldsBC.idxOf e) (14, 16) = e := fun e he => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_idxOf he]; rfl
  -- `2 * (extraHor.length + 1) + rlist₁.length = 6`, so `extraHor.length ∈ {0, 1, 2}`:
  have hsum6 : 2 * extraHor.length + rlist₁.length = 4 := by omega
  by_cases h0 : extraHor.length = 0
  · -- **Subcase 9a: `1h4f`.**
    have hex_nil : extraHor = [] := List.eq_nil_of_length_eq_zero h0
    have hr4 : rlist₁.length = 4 := by omega
    match hrl : rlist₁, hr4 with
    | [t₁, t₂, t₃, t₄], _ =>
      rw [hex_nil] at hfeas₁
      have hsub4 : [t₁.2, t₂.2, t₃.2, t₄.2].Sublist foldsBC := by simpa using hr_sub_bc
      have m1 : t₁.2 ∈ foldsBC := hsub4.subset (by simp)
      have m2 : t₂.2 ∈ foldsBC := hsub4.subset (by simp)
      have m3 : t₃.2 ∈ foldsBC := hsub4.subset (by simp)
      have m4 : t₄.2 ∈ foldsBC := hsub4.subset (by simp)
      have h12 := sublist_idx_lt foldsBC_nodup
        ((List.Sublist.cons_cons t₁.2 (List.Sublist.cons_cons t₂.2 (List.nil_sublist [t₃.2, t₄.2]))).trans hsub4)
      have h23 := sublist_idx_lt foldsBC_nodup
        ((List.Sublist.cons t₁.2 (List.Sublist.cons_cons t₂.2 (List.Sublist.cons_cons t₃.2 (List.nil_sublist [t₄.2])))).trans hsub4)
      have h34 := sublist_idx_lt foldsBC_nodup
        ((List.Sublist.cons t₁.2 (List.Sublist.cons t₂.2 (List.Sublist.cons_cons t₃.2 (List.Sublist.cons_cons t₄.2 .slnil)))).trans hsub4)
      have hl8 : foldsBC.idxOf t₄.2 < 8 := foldsBC_len ▸ List.idxOf_lt_length_of_mem m4
      set i := foldsBC.idxOf t₁.2; set j := foldsBC.idxOf t₂.2
      set k' := foldsBC.idxOf t₃.2; set l := foldsBC.idxOf t₄.2
      have hgi := hget_bc t₁.2 m1; have hgj := hget_bc t₂.2 m2
      have hgk := hget_bc t₃.2 m3; have hgl := hget_bc t₄.2 m4
      have hok := lookupT3_1h4f_ok i (List.mem_range.mpr (by omega))
        j (List.mem_range.mpr (by omega)) k' (List.mem_range.mpr (by omega)) l (List.mem_range.mpr hl8)
        h12 h23 h34 (by rw [hgi, hgj, hgk, hgl]; simpa using hfeas₁)
      rw [hgi, hgj, hgk, hgl] at hok
      set r := lookupT3_1h4f i j k' l
      exact dispatch r.1.1 r.2 hok.2.1 hok.2.2.1 (mem_orbitsT3_of_chunk r.1.2 hok.2.2.2.1)
        (by rw [hex_nil]; exact hok.2.2.2.2.1) (by simpa using hok.2.2.2.2.2)
  · by_cases h1e : extraHor.length = 1
    · -- **Subcase 9b: `2h2f`.**
      have hr2 : rlist₁.length = 2 := by omega
      match hxl : extraHor, h1e, hrl : rlist₁, hr2 with
      | [e₁], _, [t₁, t₂], _ =>
        have me1 : e₁ ∈ allHorT3 := hex_sub.subset (by simp)
        have hei : allHorT3.idxOf e₁ < 61 := allHorT3_len ▸ List.idxOf_lt_length_of_mem me1
        have hsub2 : [t₁.2, t₂.2].Sublist foldsBC := by simpa using hr_sub_bc
        have m1 : t₁.2 ∈ foldsBC := hsub2.subset (by simp)
        have m2 : t₂.2 ∈ foldsBC := hsub2.subset (by simp)
        have h12 := sublist_idx_lt foldsBC_nodup hsub2
        have hj8 : foldsBC.idxOf t₂.2 < 8 := foldsBC_len ▸ List.idxOf_lt_length_of_mem m2
        set ei := allHorT3.idxOf e₁; set i := foldsBC.idxOf t₁.2; set j := foldsBC.idxOf t₂.2
        have hge := hget_hor e₁ me1; have hgi := hget_bc t₁.2 m1; have hgj := hget_bc t₂.2 m2
        have hok := lookupT3_2h2f_ok ei hei i j (by omega) hj8 h12
          (by rw [hge, hgi, hgj]; simpa using hfeas₁)
        rw [hge, hgi, hgj] at hok
        set r := lookupT3_2h2f ei i j
        exact dispatch r.1.1 r.2 hok.2.1 hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2.1
          (by simpa using hok.2.2.2.2.2)
    · -- **Subcase 9c: `3h0f`.**
      have h2e : extraHor.length = 2 := by omega
      have hr0 : rlist₁.length = 0 := by omega
      have hr_nil : rlist₁ = [] := List.eq_nil_of_length_eq_zero hr0
      match hxl : extraHor, h2e with
      | [e₁, e₂], _ =>
        rw [hr_nil] at hfeas₁
        have me1 : e₁ ∈ allHorT3 := hex_sub.subset (by simp)
        have me2 : e₂ ∈ allHorT3 := hex_sub.subset (by simp)
        have h12 := sublist_idx_lt allHorT3_nodup hex_sub
        have hej : allHorT3.idxOf e₂ < 61 := allHorT3_len ▸ List.idxOf_lt_length_of_mem me2
        set ei := allHorT3.idxOf e₁; set ej := allHorT3.idxOf e₂
        have hge1 := hget_hor e₁ me1; have hge2 := hget_hor e₂ me2
        have hok := lookupT3_3h0f_ok ei ej (by omega) hej h12
          (by rw [hge1, hge2]; simpa using hfeas₁)
        rw [hge1, hge2] at hok
        set r := lookupT3_3h0f ei ej
        exact dispatch r.1.1 r.2 hok.2.1 hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2.1
          (by rw [hr_nil, hok.2.2.2.2.2]; simp [mapsEdgeSet])

end Hyp

end MathProofs.ErdosGyarfas.DiameterFour.MixedHub43
