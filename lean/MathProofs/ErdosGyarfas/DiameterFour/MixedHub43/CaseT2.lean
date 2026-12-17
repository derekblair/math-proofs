import MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.Basic
import MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.NormalizeT2

/-!
# Mixed hubs at order 43: Step 4 (`b₃ = 0, t = 2`)

Assuming `no_t0` and `no_a2`, no W-root `x` has `surplus G x 3 = 0` and `t(x) = 2`
(`Hyp.no_b3_eq_0_t2`). At such an `x`, `k ∈ L₃(x)` and `h ∈ L₄(x)`, and `horiz₃ + b₄ = 5`.
The two branches not containing `k` both have W-roots; they cannot both see `k` (`C₈`,
`no_both_see_l3_tree`) and cannot both see `h` (`C₈`, `no_both_see_rim_tree`), so one sees `h`
(normalized to branch `1`) and the other sees `k` (normalized to edge `(14, 18)` with `k = f 18`).
The two remaining subcases `(2h, 1f)` and `(1h, 3f)` normalize via `NormalizeT2` to the `181`
orbits in `CertsT2.refuted_t2`.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub43

open SimpleGraph Finset RootedTree TreeChart Defs CertsT2 NormalizeT2

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def leafBitsOf (b off : ℕ) : ℕ :=
  let s := off / 2
  let l0 := off % 2
  (s <<< (3 * b)) ||| (l0 <<< (3 * b + 1 + s))

private def normT2Init (bh u lk : ℕ) : ℕ :=
  let b1 := bh - 1
  let b2 := (u - 10) / 4
  let p := match b1, b2 with
    | 0, 1 => 0 | 1, 0 => 1 | 0, 2 => 2 | 1, 2 => 3 | 2, 0 => 4 | _, _ => 5
  512 * p + (leafBitsOf 1 ((u - 10) % 4) ||| leafBitsOf 2 ((lk - 10) % 4))

private theorem normT2Init_ok : ∀ bh ∈ [1, 2, 3], ∀ u ∈ TreeChart.parents, ∀ lk ∈ TreeChart.parents,
    bh ≠ anc u → bh ≠ anc lk → anc u ≠ anc lk →
    fullAut (normT2Init bh u lk) 1 = bh ∧
    fullAut (normT2Init bh u lk) 14 = u ∧
    fullAut (normT2Init bh u lk) 18 = lk := by decide +kernel

private theorem orbitsT2_spec : ∀ s ∈ orbitsT2,
    s.1.Nodup ∧ (∀ e ∈ s.1, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22) ∧
    s.2.Nodup ∧ (∀ e ∈ s.2, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 ∧ anc e.1 = anc e.2) ∧
    22 + s.2.length + (TreeChart.freshSlots [(18, 2)] s.1 s.2).length = 43 := by decide +kernel

private theorem sublist_idx_three' {α : Type*} [DecidableEq α] {xs : List α} (hnd : xs.Nodup)
    {a b c : α} (hsub : [a, b, c].Sublist xs) :
    xs.idxOf a < xs.idxOf b ∧ xs.idxOf b < xs.idxOf c ∧ xs.idxOf c < xs.length := by
  have hmem : ∀ x ∈ ([a, b, c] : List α), x ∈ xs := fun x hx => hsub.subset hx
  have hlt : ∀ {x y : α}, [x, y].Sublist xs → xs.idxOf x < xs.idxOf y := by
    intro x y hxy
    clear hsub hmem a b c
    induction xs with
    | nil => cases hxy
    | cons z zs ih =>
      have ⟨hz, hnd'⟩ := List.nodup_cons.mp hnd
      cases hxy with
      | cons _ h =>
        have hx : x ∈ zs := h.subset (by simp)
        have hy : y ∈ zs := h.subset (by simp)
        have hxz : z ≠ x := fun e => hz (e ▸ hx)
        have hyz : z ≠ y := fun e => hz (e ▸ hy)
        simp only [List.idxOf_cons_ne _ hxz, List.idxOf_cons_ne _ hyz]
        exact Nat.succ_lt_succ (ih hnd' h)
      | cons_cons _ h =>
        have hy : y ∈ zs := h.subset (by simp)
        have hxy : x ≠ y := fun e => hz (e ▸ hy)
        simp only [List.idxOf_cons_self, List.idxOf_cons_ne _ hxy]
        exact Nat.zero_lt_succ _
  have hab : [a, b].Sublist xs :=
    (List.Sublist.cons_cons a (List.Sublist.cons_cons b (List.nil_sublist [c]))).trans hsub
  have hbc : [b, c].Sublist xs :=
    (List.Sublist.cons a (List.Sublist.cons_cons b (List.Sublist.cons_cons c .slnil))).trans hsub
  exact ⟨hlt hab, hlt hbc, List.idxOf_lt_length_of_mem (hmem c (by simp))⟩

variable {h k : V}

namespace Hyp

variable (H : Hyp G h k)
include H

/-- **Step 4 (`b₃ = 0, t = 2`).** Assuming `no_t0` and `no_a2`, no W-root has `b₃ = 0` and `t = 2`. -/
theorem no_b3_eq_0_t2
    (no_t0 : ∀ w : V, 3 ≤ G.dist h w → 3 ≤ G.dist k w →
      1 ≤ ∑ u ∈ layer G w 3, (G.degree u - 3))
    (no_a2 : ∀ w : V, 3 ≤ G.dist h w → 3 ≤ G.dist k w → horiz G w 2 = 0)
    {x : V} (hx : 3 ≤ G.dist h x) (hx' : 3 ≤ G.dist k x)
    (hb3 : surplus G x 3 = 0) (ht2 : ∑ u ∈ layer G x 3, (G.degree u - 3) = 2) : False := by
  have hc := H.conn
  have hid := H.identity hx hx'
  have ha2 := no_a2 x hx hx'
  have h1 : horiz G x 1 = 0 := by omega
  have b2 : surplus G x 2 = 0 := by omega
  rw [ht2] at hid
  rw [H.excess_eq x] at ht2
  have dxk : G.dist x k = 3 := by
    by_contra h'; by_cases hh : G.dist x h = 3 <;> simp [hh, h'] at ht2
  have dxh : G.dist x h = 4 := by
    have le4 := H.diam.2 x h
    have ne3 : G.dist x h ≠ 3 := by intro e; simp [e, dxk] at ht2
    rw [SimpleGraph.dist_comm] at hx; omega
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
      have t := dist_le_dist_add hc x (f₀ br) h
      rw [dbr] at t; rw [SimpleGraph.dist_comm (u := h)]; omega
    have wbk : 3 ≤ G.dist k (f₀ br) := hfk ▸ H.dist_ge_three_of_anc_ne hT₀ h1 hpos hlt hlk1 hlk2 hne
    have ht := no_t0 (f₀ br) wbh wbk
    rw [H.excess_eq] at ht
    by_cases hh : G.dist (f₀ br) h = 3
    · exact Or.inl hh
    · right; by_contra hk'; simp [hh, hk'] at ht
  -- Exactly one of `b1, b2'` sees `h` (`bh`) and the other sees `k` (`bk`).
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
  -- From `G.dist (f₀ bk) k = 3`, get `u` in branch `bk` adjacent to `k = f₀ lk`.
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
  have hf1_18 : f₁ 18 = k := (congrArg f₀ hinit.2.2).trans hfk
  have h1418 : G.Adj (f₁ 14) (f₁ 18) := by
    change G.Adj (f₀ (fullAut c₀ 14)) (f₀ (fullAut c₀ 18))
    rw [hinit.2.1, hinit.2.2]; exact huk
  have d1_h : G.dist (f₁ 1) h = 3 := hf1_1 ▸ d_bh_h
  -- Extract all horizontal edges and rim folds on `f₁`.
  obtain ⟨hor₁, -, hhor_nd, hhor_len, hhor_v, hhor_all⟩ := horiz_extract_tree hc hT₁
  obtain ⟨rlist₁, hr_sub, hr_nd, hr_len, hr_v, hr_all⟩ := fold_extract_tree hc hT₁ H.no4 H.no8
  have h1418_mem : (14, 18) ∈ hor₁ := hhor_all 14 18 (by decide) (by decide) (by decide) h1418
  have hdeg₁ : ∀ l, 10 ≤ l → l < 22 → G.degree (f₁ l) = 3 + excessOf [(18, 2)] l := by
    intro l hl1 hl2
    by_cases h18 : l = 18
    · subst h18; rw [hf1_18, H.dk]; decide
    · have nh : f₁ l ≠ h := fun e => by have := (hT₁.dists_three hl1 hl2).1; rw [e] at this; omega
      have nk : f₁ l ≠ k := fun e => h18 (hT₁.inj l hl2 18 (by decide) (e.trans hf1_18.symm))
      rw [H.cubic _ nh nk]; simp [excessOf, Ne.symm h18]
  have hfeas₁ : isFeas [(18, 2)] hor₁ (rlist₁.map Prod.snd) = true :=
    isFeas_of_tree hT₁ hdeg₁ hhor_nd hhor_v hr_nd
      (fun t ht => let hv := hr_v t ht; ⟨hv.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2⟩)
  -- Shared dispatcher once `(code < 512, spec ∈ orbitsT2)` is obtained!
  have dispatch : ∀ (code : ℕ) (s : T2Spec),
      code < 512 → fullAut code 18 = 18 → s ∈ orbitsT2 →
      mapsEdgeSet (fullAut code) s.1 hor₁ = true →
      mapsEdgeSet (fullAut code) s.2 (rlist₁.map Prod.snd) = true → False := by
    intro code s hc512 hfix18 hs_mem hs_hm hs_fm
    obtain ⟨hsh_nd, hsh_v, hsf_nd, hsf_v, hsn⟩ := orbitsT2_spec s hs_mem
    have hσ := isAut_fullAut code
    have hT₂ := hT₁.comp hσ
    have hfk₂ : (f₁ ∘ fullAut code) 18 = k := by change f₁ (fullAut code 18) = k; rw [hfix18, hf1_18]
    have hfix1 : (f₁ ∘ fullAut code) 1 = f₁ 1 := by
      change f₁ (fullAut code 1) = f₁ 1; rw [(fullAut_fix_all hc512).1]
    obtain ⟨hhor2_adj, hhor2_all⟩ := horiz_transfer hT₁ hσ hs_hm hsh_v
      (fun d hd => (hhor_v d hd).2.2.2) hhor_all
    obtain ⟨rlist₂, hsnd₂, hnd₂, hv₂, hall₂⟩ := fold_transfer hT₁ hσ hsf_v hr_nd
      (fun t ht => let hv := hr_v t ht; ⟨hv.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2⟩)
      hr_all hs_fm hsf_nd H.no4
    have hdeg₂ : ∀ l, 10 ≤ l → l < 22 → G.degree ((f₁ ∘ fullAut code) l) = 3 + excessOf [(18, 2)] l := by
      intro l hl1 hl2
      by_cases h18 : l = 18
      · subst h18; rw [hfk₂, H.dk]; decide
      · have nh : (f₁ ∘ fullAut code) l ≠ h := fun e => by have := (hT₂.dists_three hl1 hl2).1; rw [e] at this; omega
        have nk : (f₁ ∘ fullAut code) l ≠ k := fun e => h18 (hT₂.inj l hl2 18 (by decide) (e.trans hfk₂.symm))
        rw [H.cubic _ nh nk]; simp [excessOf, Ne.symm h18]
    obtain ⟨-, g, hgtree, hErange, hE, hCl, hfar, hsurj⟩ := TreeChart.exists_labels hc hT₂
      (n := 43) (near := [(18, 2)]) (hor := s.1) (rlist := rlist₂)
      hdeg₂ hsh_nd hsh_v hhor2_adj hhor2_all hnd₂ hv₂
      (fun r' dr' => nbrAt_le_two_of_tree hc hT₂ H.no4 H.no8 dr') hall₂
      (by rw [show rlist₂.length = s.2.length by rw [← List.length_map Prod.snd, hsnd₂], hsnd₂]; exact hsn)
    rw [hsnd₂] at hErange hE hCl hsurj
    -- Since `G.dist (f₂ 1) h = 3`, `h` has an L3 parent `l` in branch `1`, so `p ∈ branchRim ... 1`!
    obtain ⟨ph, hph1, hph2, hgph, hbr⟩ := hsurj h dxh
    have df1' : G.dist x ((f₁ ∘ fullAut code) 1) = 1 := by rw [hT₂.dist 1 (by decide)]; decide
    obtain ⟨p, q, h1p, hpq, hqh, dp, dq⟩ := dist_three_step_layer4 hc df1' dxh (hfix1.symm ▸ d1_h)
    obtain ⟨l1, hl1a, hl1b, rfl⟩ := hT₂.cover₃ hc dq
    have hpl1 : p = (f₁ ∘ fullAut code) (par l1) := hT₂.up l1 hl1a hl1b p hpq.symm dp
    have hanc1 : anc l1 = 1 := by
      have hlt10 : par l1 < 10 := par_lt_ten l1 hl1b
      obtain ⟨j, hj, hmj, heq⟩ := hT₂.nbr (par l1) hlt10 _ (hpl1 ▸ h1p.symm)
      have hj1 : j = 1 := hT₂.inj j hj 1 (by decide) heq.symm
      rw [hj1] at hmj
      rcases hmj with ⟨h', -⟩ | ⟨h', -⟩
      · rw [par_par_eq_anc l1 hl1b hl1a] at h'; exact h'.symm
      · have hp4 : 4 ≤ par l1 := (anc_of_three l1 hl1b hl1a).2.2.2.1
        have := lay_two_three (par l1) (by omega) hp4
        have : par 1 = 0 := by decide
        omega
    have hph_br1 : rimBranch [(18, 2)] s.1 s.2 ph = 1 := (hbr l1 hl1a hl1b hqh).trans hanc1
    have hph_mem : ph ∈ branchRim 43 [(18, 2)] s.1 s.2 1 := by
      unfold branchRim
      rw [List.mem_filter]
      exact ⟨List.mem_map.mpr ⟨ph - 22, List.mem_range.mpr (by omega), by omega⟩, decide_eq_true hph_br1⟩
    exact H.false_of_chart_labels_init0_swap g hErange hE hCl hfar hph2 (by decide) hgph
      ((hgtree 18 (by decide)).trans hfk₂) (refuted_t2 s hs_mem ph hph_mem)
  -- `2 * hor₁.length + rlist₁.length = 5` and `1 ≤ hor₁.length`, so `(2, 1)` or `(1, 3)`.
  have hsum5 : 2 * hor₁.length + rlist₁.length = 5 := by omega
  have hhor_pos : 1 ≤ hor₁.length := List.length_pos_of_mem h1418_mem
  by_cases h2h : hor₁.length = 2
  · -- **Subcase 4a: `2h1f`.**
    have hr1 : rlist₁.length = 1 := by omega
    match hhl : hor₁, h2h, hrl : rlist₁, hr1 with
    | [e₁, e₂], _, [t₀], _ =>
      have hv0 := hr_v t₀ (by simp)
      have hne12 : e₁ ≠ e₂ := (List.nodup_cons.mp hhor_nd).1 |> fun h => fun e => h (by simp [e])
      obtain ⟨e, he_mem, he_ne, he_perm, hpd⟩ :
          ∃ e, e ∈ ([e₁, e₂] : List (ℕ × ℕ)) ∧ e ≠ (14, 18) ∧
            (∀ x, x ∈ ([e₁, e₂] : List (ℕ × ℕ)) ↔ x ∈ ([(14, 18), e] : List (ℕ × ℕ))) ∧
            (∀ l, pairDeg [e₁, e₂] l = pairDeg [(14, 18), e] l) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1418_mem
        rcases h1418_mem with rfl | rfl
        · exact ⟨e₂, by simp, hne12.symm, fun _ => Iff.rfl, fun _ => rfl⟩
        · refine ⟨e₁, by simp, hne12, fun _ => by simp [or_comm], fun l => ?_⟩
          unfold pairDeg; simp only [List.filter_cons, List.filter_nil]
          by_cases c1 : e₁.1 = l ∨ e₁.2 = l <;> by_cases c2 : (14 : ℕ) = l ∨ (18 : ℕ) = l <;> simp [c1, c2]
      have hev := hhor_v e he_mem
      have hfeas' : isFeas [(18, 2)] [(14, 18), e] [t₀.2] = true := by
        unfold isFeas at hfeas₁ ⊢
        rw [List.all_eq_true] at hfeas₁ ⊢
        intro l hl
        have := hfeas₁ l hl
        simpa [hpd l] using this
      have hok := lookupT2_2h1f_ok e.1 (TreeChart.mem_parents_iff.mpr ⟨hev.1, by omega⟩)
        e.2 (TreeChart.mem_parents_iff.mpr ⟨by omega, hev.2.2.1⟩) hev.2.1 he_ne t₀.2 hv0.2.1 hfeas'
      set r := lookupT2_2h1f e.1 e.2 t₀.2.1 t₀.2.2
      have hmap_hor : mapsEdgeSet (fullAut r.1) r.2.1 [e₁, e₂] = true := by
        have hm := hok.2.2.2.1
        simp only [mapsEdgeSet, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem,
          decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at hm ⊢
        exact ⟨fun d hd => (he_perm _).mpr (hm.1 d hd), fun d hd => hm.2 d ((he_perm d).mp hd)⟩
      exact dispatch r.1 r.2 hok.1 hok.2.1 hok.2.2.1 hmap_hor (by simpa using hok.2.2.2.2)
  · -- **Subcase 4b: `1h3f`.**
    have h1h : hor₁.length = 1 := by omega
    have hr3 : rlist₁.length = 3 := by omega
    match hhl : hor₁, h1h, hrl : rlist₁, hr3 with
    | [e₀], _, [t₁, t₂, t₃], _ =>
      have he0 : e₀ = (14, 18) := (List.mem_singleton.mp h1418_mem).symm
      subst he0
      have hv1 := hr_v t₁ (by simp); have hv2 := hr_v t₂ (by simp); have hv3 := hr_v t₃ (by simp)
      have hvf_len : validFolds.length = 12 := by decide
      have hsub3 : [t₁.2, t₂.2, t₃.2].Sublist validFolds := by simpa using hr_sub
      obtain ⟨hij, hjk, hk12⟩ := sublist_idx_three' validFolds_nodup hsub3
      rw [hvf_len] at hk12
      set i := validFolds.idxOf t₁.2
      set j := validFolds.idxOf t₂.2
      set k' := validFolds.idxOf t₃.2
      have hget : ∀ e ∈ validFolds, validFolds.getD (validFolds.idxOf e) (10, 12) = e := fun e he => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_idxOf he]; rfl
      have hgi : validFolds.getD i (10, 12) = t₁.2 := hget t₁.2 hv1.2.1
      have hgj : validFolds.getD j (10, 12) = t₂.2 := hget t₂.2 hv2.2.1
      have hgk : validFolds.getD k' (10, 12) = t₃.2 := hget t₃.2 hv3.2.1
      have hok := lookupT2_1h3f_ok i (List.mem_range.mpr (by omega))
        j (List.mem_range.mpr (by omega)) k' (List.mem_range.mpr hk12) hij hjk
        (by rw [hgi, hgj, hgk]; simpa using hfeas₁)
      rw [hgi, hgj, hgk] at hok
      set r := lookupT2_1h3f i j k'
      exact dispatch r.1 r.2 hok.1 hok.2.1 hok.2.2.1 hok.2.2.2.1 (by simpa using hok.2.2.2.2)

end Hyp

end MathProofs.ErdosGyarfas.DiameterFour.MixedHub43
