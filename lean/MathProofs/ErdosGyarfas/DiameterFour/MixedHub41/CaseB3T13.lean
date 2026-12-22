import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.Basic
import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.NormalizeB3T13

/-!
# Mixed hubs at order 41: Steps 5b (`b₃ = 1, t = 1`) and 6 (`IsWEdgeRoot, b₃ = 1, t = 3`)

* `Hyp.no_b3_eq_1_t1` (Step 5b): assuming `no_t0`, `no_a2`, and `no_t2`, no W-root has `b₃ = 1`
  and `t = 1`. Either `horiz₃ = 0` (`no_b3_t1_no_hor`) or `horiz₃ = 2, b₄ = 0`, where the single
  L3 edge must connect `{10}` to branch `3`, normalizing to `hor = [(10, 17)]` with `h ∈ {10, 17}`
  (`CertsB3T13.ref_b3_t1_10` / `ref_b3_t1_17`).
* `Hyp.no_b3_eq_1_t3_of_wedge` (Step 6): once `t ∈ {0, 1, 2}` are excluded for all W-roots, every
  W-vertex has `t = 3`. At a W-edge root with `b₃ = 1, t = 3`, some branch root `f b` is a W-vertex
  (`wmask ≠ 0`), forcing two distinct L3 edges touching `h` and `k` (`2 ≤ a₃`), hence `a₃ = 2,
  b₄ = 0` and `mB3T3Valid lh lk hor = true`, dispatched via `NormalizeB3T13.lookupB3T3` to the
  `60` orbits of `CertsB3T13.refuted_b3_t3`.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub41

open SimpleGraph Finset MergedTree MergedChart TreeChart
open MixedHub43.Defs MixedHub41.Defs CertsB3T13 NormalizeB3T13

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem or_mod2_b313 (a b : ℕ) : (a ||| b) % 2 = 1 ↔ a % 2 = 1 ∨ b % 2 = 1 := by
  have h0 : ∀ n : ℕ, n % 2 = 1 ↔ n.testBit 0 = true := fun n => by rw [Nat.testBit_zero]; simp
  rw [h0, h0, h0, Nat.testBit_or, Bool.or_eq_true]

private def mCBase41 (lc : ℕ) : ℕ :=
  match lc with | 17 => 0 | 18 => 16 | 19 => 8 | _ => 40

private theorem mCBase41_ok : ∀ lc ∈ [17, 18, 19, 20],
    mAut (mCBase41 lc) 10 = 10 ∧ mAut (mCBase41 lc) 17 = lc := by decide +kernel

private theorem allMTreePairs_len : allMTreePairs.length = 55 := by decide +kernel

private theorem orbitsB3T3_spec : ∀ s ∈ orbitsB3T3,
    10 ≤ s.1 ∧ s.1 < 21 ∧ 10 ≤ s.2.1 ∧ s.2.1 < 21 ∧ s.1 ≠ s.2.1 ∧
    s.2.2.Nodup ∧ (∀ e ∈ s.2.2, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 21) ∧
    21 + 0 + (MergedChart.freshSlots [(s.1, 1), (s.2.1, 2)] s.2.2 []).length = 41 := by
  decide +kernel

private theorem sublist_idx_lt_b313 {α : Type*} [DecidableEq α] {xs : List α} (hnd : xs.Nodup)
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

private theorem mKBranchCov_bit_one_of_edge (lu : ℕ) (hor : List (ℕ × ℕ)) {b : ℕ}
    (_hb : 0 < b) (_hb' : b < 4) {e : ℕ × ℕ} (he : e ∈ hor)
    (hcond : (e.1 = lu ∧ (mLabelMask e.2 >>> (b - 1)) % 2 = 1) ∨
             (e.2 = lu ∧ (mLabelMask e.1 >>> (b - 1)) % 2 = 1)) :
    (mKBranchCov lu hor >>> (b - 1)) % 2 = 1 := by
  have hbit_or : ∀ a c : ℕ, (a >>> (b - 1)) % 2 = 1 → ((a ||| c) >>> (b - 1)) % 2 = 1 := fun a c ha => by
    rw [Nat.shiftRight_or_distrib, or_mod2_b313]; exact Or.inl ha
  have hfold_mono : ∀ (es : List (ℕ × ℕ)) (acc : ℕ), (acc >>> (b - 1)) % 2 = 1 →
      ((es.foldl (fun m e =>
        let m1 := if e.1 = lu then m ||| mLabelMask e.2 else m
        if e.2 = lu then m1 ||| mLabelMask e.1 else m1) acc) >>> (b - 1)) % 2 = 1 := by
    intro es; induction es with
    | nil => intro acc h; exact h
    | cons x rest ih =>
      intro acc h; apply ih; dsimp only; split_ifs
      · exact hbit_or _ _ (hbit_or _ _ h)
      · exact hbit_or _ _ h
      · exact hbit_or _ _ h
      · exact h
  have hfold_hit : ∀ (es : List (ℕ × ℕ)) (acc : ℕ), e ∈ es →
      ((es.foldl (fun m e =>
        let m1 := if e.1 = lu then m ||| mLabelMask e.2 else m
        if e.2 = lu then m1 ||| mLabelMask e.1 else m1) acc) >>> (b - 1)) % 2 = 1 := by
    intro es; induction es with
    | nil => intro _ hm; cases hm
    | cons hd tl ih =>
      intro acc hm; simp only [List.foldl_cons]
      rcases List.mem_cons.mp hm with rfl | htl
      · apply hfold_mono
        rcases hcond with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [h1, ↓reduceIte]
          have hb1 : ((acc ||| mLabelMask e.2) >>> (b - 1)) % 2 = 1 := by
            rw [Nat.shiftRight_or_distrib, or_mod2_b313]; exact Or.inr h2
          split_ifs; exact hbit_or _ _ hb1; exact hb1
        · simp only [h1, ↓reduceIte]
          rw [Nat.shiftRight_or_distrib, or_mod2_b313]; exact Or.inr h2
      · exact ih _ htl
  exact hfold_hit hor (mLabelMask lu) he

private theorem mKBranchCov_lt8_b313 (lu : ℕ) (hlu : lu ∈ mparents) (hor : List (ℕ × ℕ))
    (hhor : ∀ e ∈ hor, 10 ≤ e.1 ∧ e.1 < 21 ∧ 10 ≤ e.2 ∧ e.2 < 21) :
    mKBranchCov lu hor < 8 := by
  have hor_lt : ∀ a c, a < 8 → c < 8 → (a ||| c) < 8 := fun a c ha hc' => by
    have : ∀ x ∈ List.range 8, ∀ y ∈ List.range 8, (x ||| y) < 8 := by decide
    exact this a (List.mem_range.mpr ha) c (List.mem_range.mpr hc')
  have hm_lt : ∀ u ∈ mparents, mLabelMask u < 8 := by decide
  have hfold : ∀ (es : List (ℕ × ℕ)) (acc : ℕ), acc < 8 →
      (∀ e ∈ es, 10 ≤ e.1 ∧ e.1 < 21 ∧ 10 ≤ e.2 ∧ e.2 < 21) →
      es.foldl (fun m e =>
        let m1 := if e.1 = lu then m ||| mLabelMask e.2 else m
        if e.2 = lu then m1 ||| mLabelMask e.1 else m1) acc < 8 := by
    intro es; induction es with
    | nil => intro acc h _; exact h
    | cons e rest ih =>
      intro acc hacc hve
      have he := hve e List.mem_cons_self
      apply ih _ _ (fun e' he' => hve e' (List.mem_cons_of_mem e he'))
      have s1 := hm_lt e.2 (mem_mparents_iff.mpr ⟨he.2.2.1, he.2.2.2⟩)
      have s2 := hm_lt e.1 (mem_mparents_iff.mpr ⟨he.1, he.2.1⟩)
      dsimp only; split_ifs
      · exact hor_lt _ _ (hor_lt _ _ hacc s1) s2
      · exact hor_lt _ _ hacc s2
      · exact hor_lt _ _ hacc s1
      · exact hacc
  exact hfold hor _ (hm_lt lu hlu) hhor

variable {h k : V}

namespace Hyp

variable (H : Hyp G h k)
include H

/-- **Step 5b (`b₃ = 1, t = 1`).** Assuming `no_t0`, `no_a2`, and `no_t2`, no W-root has `b₃ = 1`
and `t = 1`. -/
theorem no_b3_eq_1_t1
    (no_t0 : ∀ w : V, H.IsW w → 1 ≤ ∑ u ∈ layer G w 3, (G.degree u - 3))
    (no_a2 : ∀ w : V, H.IsW w → horiz G w 2 = 0)
    (no_t2 : ∀ w : V, H.IsW w → ∑ u ∈ layer G w 3, (G.degree u - 3) ≠ 2)
    {x : V} (hx : H.IsW x)
    (hb3 : surplus G x 3 = 1) (ht1 : ∑ u ∈ layer G x 3, (G.degree u - 3) = 1) : False := by
  have hc := H.conn
  have hid := H.identity hx.1 hx.2
  have ha2 := no_a2 x hx
  have h1 : horiz G x 1 = 0 := by omega
  have b2 : surplus G x 2 = 0 := by omega
  by_cases h3z : horiz G x 3 = 0
  · exact H.no_b3_t1_no_hor no_t0 no_a2 no_t2 hx hb3 ht1 h3z
  · rw [ht1] at hid
    obtain ⟨m3, hm3⟩ := even_horiz (G := G) x 3
    have h3 : horiz G x 3 = 2 := by omega
    have b4 : surplus G x 4 = 0 := by omega
    rw [H.excess_eq x] at ht1
    have dxh : G.dist x h = 3 := by by_contra hh; by_cases hk : G.dist x k = 3 <;> simp [hh, hk] at ht1
    have dxk : G.dist x k = 4 := by
      have le4 := H.diam.2 x k; have ne3 : G.dist x k ≠ 3 := by intro hk; simp [dxh, hk] at ht1
      have := hx.2; rw [SimpleGraph.dist_comm] at this; omega
    have cub2 : ∀ {v}, G.dist x v ≤ 2 → G.degree v = 3 := fun {v} dv =>
      H.cubic v (fun e => by subst e; omega) (fun e => by subst e; omega)
    obtain ⟨f₀, hM₀⟩ := MergedTree.exists_mtree hc cub2 h1 ha2 b2 H.no4 hb3
    obtain ⟨lh, hlh1, hlh2, hfh⟩ := hM₀.cover₃ hc dxh
    obtain ⟨hor₀, -, hhor_nd, hhor_len, hhor_v, hhor_all⟩ := MixedHub43.horiz_extract_mtree hc hM₀
    have h1h : hor₀.length = 1 := by omega
    match hhl : hor₀, h1h with
    | [e], _ =>
      have he := hhor_v e (by simp)
      -- Every branch outside `mLabelMask lh` forces an edge in `hor₀ = [e]` from `lh` to that branch!
      have hcov_h : ∀ b ∈ [1, 2, 3], (mLabelMask lh >>> (b - 1)) % 2 = 0 →
          (e.1 = lh ∧ (mLabelMask e.2 >>> (b - 1)) % 2 = 1) ∨
          (e.2 = lh ∧ (mLabelMask e.1 >>> (b - 1)) % 2 = 1) := by
        intro b hb hz
        have hbr : 0 < b ∧ b < 4 := by simp at hb; omega
        have db : G.dist x (f₀ b) = 1 := by rw [hM₀.dist b (by omega)]; exact lay_one b (by omega) hbr.1 hbr.2
        have wh : 3 ≤ G.dist h (f₀ b) := hfh ▸ mtree_dist_ge_three_of_mask_zero hc hM₀ h1 hbr.1 hbr.2 hlh1 hlh2 hz
        have wk : 3 ≤ G.dist k (f₀ b) := by
          have t := dist_le_dist_add hc x (f₀ b) k; rw [db] at t; rw [SimpleGraph.dist_comm (u := k)]; omega
        have hd3 := H.dist_h_eq_three_of_no_t0_no_t2 no_t0 no_t2 ⟨wh, wk⟩
        obtain ⟨l, hl1, hl2, hml, hadj⟩ := mtree_horiz_of_dist_three hc hM₀ h1 ha2 hbr.1 hbr.2 hlh1 hlh2 (hfh.symm ▸ hd3)
        have hne : l ≠ lh := fun eq => by rw [eq] at hml; omega
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have heq := List.mem_singleton.mp (hhor_all l lh hl1 hlt hlh2 hadj)
          exact Or.inr ⟨congrArg Prod.snd heq.symm, (congrArg Prod.fst heq.symm) ▸ hml⟩
        · have heq := List.mem_singleton.mp (hhor_all lh l hlh1 hgt hl2 hadj.symm)
          exact Or.inl ⟨congrArg Prod.fst heq.symm, (congrArg Prod.snd heq.symm) ▸ hml⟩
      -- Only `e = (10, lc)` (`lc ∈ [17, 18, 19, 20]`) with `lh ∈ {10, lc}` covers all 3 branches!
      have h10_lc : e.1 = 10 ∧ e.2 ∈ [17, 18, 19, 20] ∧ (lh = 10 ∨ lh = e.2) := by
        have hfin : ∀ u ∈ mparents, ∀ p ∈ allMTreePairs,
            (∀ b ∈ [1, 2, 3], (mLabelMask u >>> (b - 1)) % 2 = 0 →
              (p.1 = u ∧ (mLabelMask p.2 >>> (b - 1)) % 2 = 1) ∨
              (p.2 = u ∧ (mLabelMask p.1 >>> (b - 1)) % 2 = 1)) →
            p.1 = 10 ∧ p.2 ∈ [17, 18, 19, 20] ∧ (u = 10 ∨ u = p.2) := by decide +kernel
        exact hfin lh (mem_mparents_iff.mpr ⟨hlh1, hlh2⟩) e
          (MixedHub43.mem_allMTreePairs_iff.mpr ⟨he.1, he.2.1, he.2.2.1⟩) hcov_h
      obtain ⟨he1, he2_mem, hlh_cases⟩ := h10_lc
      -- Normalize `e.2` to `17` fixing `10`!
      set c₀ := mCBase41 e.2
      have hσ := isMAut_mAut c₀
      have hM₁ := SingleHubHex41.isMTree_comp hM₀ hσ
      have hok := mCBase41_ok e.2 he2_mem
      have hmap_h : mapsEdgeSet (mAut c₀) [(10, 17)] [e] = true := by
        have hne_e : normEdge (mAut c₀) (10, 17) = e := by
          unfold normEdge; dsimp only; rw [hok.1, hok.2]
          have hlt : 10 ≤ e.2 := by simp at he2_mem; omega
          simp only [hlt, ↓reduceIte]
          exact Prod.ext he1.symm rfl
        simp [mapsEdgeSet, hne_e]
      obtain ⟨hhor1_adj, hhor1_all⟩ := MixedHub43.mhoriz_transfer hM₀ hσ hmap_h
        (by decide : ∀ p ∈ [(10, 17)], 10 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 < 21)
        (fun d hd => (hhor_v d hd).2.2.2) hhor_all
      have hno_fold : ∀ r, G.dist x r = 4 → 2 ≤ nbrAt G x r 3 → False := fun r dr h2 => by
        have := sub_one_le_surplus (G := G) (y := x) (i := 3) (j := 4) rfl dr; omega
      rcases hlh_cases with rfl | rfl
      · -- `lh = 10`
        have hfh₁ : (f₀ ∘ mAut c₀) 10 = h := by change f₀ (mAut c₀ 10) = h; rw [hok.1, hfh]
        have hdeg₁ : ∀ l, 10 ≤ l → l < 21 → G.degree ((f₀ ∘ mAut c₀) l) = 3 + excessOf [(10, 1)] l := by
          intro l hl1 hl2
          by_cases e10 : l = 10
          · subst e10; rw [hfh₁, H.dh]; decide
          · have nh : (f₀ ∘ mAut c₀) l ≠ h := fun eq => e10 (hM₁.inj l hl2 10 (by decide) (eq.trans hfh₁.symm))
            have nk : (f₀ ∘ mAut c₀) l ≠ k := fun eq => by have := hM₁.dist_three hl1 hl2; rw [eq] at this; omega
            rw [H.cubic _ nh nk]; simp [excessOf, Ne.symm e10]
        obtain ⟨g, hgt, hEr, hE, hCl, hfar, hsurj, -⟩ := MergedChart.exists_labels hc hM₁
          (n := 41) (near := [(10, 1)]) (hor := [(10, 17)]) (rlist := [])
          hdeg₁ (List.nodup_singleton _) (by decide) hhor1_adj hhor1_all
          List.nodup_nil (fun _ hm => by cases hm)
          (fun r' dr' => by by_contra hgt; exact hno_fold r' dr' (by omega)) (by simp; decide)
        obtain ⟨pk, hpk1, hpk2, hgpk⟩ := hsurj k dxk
        have hpk_m : pk ∈ mAllRim 41 := List.mem_map.mpr ⟨pk - 21, List.mem_range.mpr (by omega), by omega⟩
        exact H.false_of_chart_labels_init0 g hEr hE hCl hfar (by decide) hpk2
          ((hgt 10 (by decide)).trans hfh₁) hgpk (ref_b3_t1_10 pk hpk_m)
      · -- `lh = e.2` → becomes `17`
        have hfh₁ : (f₀ ∘ mAut c₀) 17 = h := by change f₀ (mAut c₀ 17) = h; rw [hok.2, hfh]
        have hdeg₁ : ∀ l, 10 ≤ l → l < 21 → G.degree ((f₀ ∘ mAut c₀) l) = 3 + excessOf [(17, 1)] l := by
          intro l hl1 hl2
          by_cases e17 : l = 17
          · subst e17; rw [hfh₁, H.dh]; decide
          · have nh : (f₀ ∘ mAut c₀) l ≠ h := fun eq => e17 (hM₁.inj l hl2 17 (by decide) (eq.trans hfh₁.symm))
            have nk : (f₀ ∘ mAut c₀) l ≠ k := fun eq => by have := hM₁.dist_three hl1 hl2; rw [eq] at this; omega
            rw [H.cubic _ nh nk]; simp [excessOf, Ne.symm e17]
        obtain ⟨g, hgt, hEr, hE, hCl, hfar, hsurj, -⟩ := MergedChart.exists_labels hc hM₁
          (n := 41) (near := [(17, 1)]) (hor := [(10, 17)]) (rlist := [])
          hdeg₁ (List.nodup_singleton _) (by decide) hhor1_adj hhor1_all
          List.nodup_nil (fun _ hm => by cases hm)
          (fun r' dr' => by by_contra hgt; exact hno_fold r' dr' (by omega)) (by simp; decide)
        obtain ⟨pk, hpk1, hpk2, hgpk⟩ := hsurj k dxk
        have hpk_m : pk ∈ mAllRim 41 := List.mem_map.mpr ⟨pk - 21, List.mem_range.mpr (by omega), by omega⟩
        exact H.false_of_chart_labels_init0 g hEr hE hCl hfar (by decide) hpk2
          ((hgt 17 (by decide)).trans hfh₁) hgpk (ref_b3_t1_17 pk hpk_m)

/-- **Step 6 (`IsWEdgeRoot, b₃ = 1, t = 3`).** Once `t = 3` holds for all W-roots and `no_a2` holds,
no W-edge root has `b₃ = 1` and `t = 3`. -/
theorem no_b3_eq_1_t3_of_wedge
    (all_t3 : ∀ w : V, H.IsW w → G.dist w h = 3 ∧ G.dist w k = 3)
    (no_a2 : ∀ w : V, H.IsW w → horiz G w 2 = 0)
    {x : V} (hxw : H.IsWEdgeRoot x)
    (hb3 : surplus G x 3 = 1) (ht3 : ∑ u ∈ layer G x 3, (G.degree u - 3) = 3) : False := by
  obtain ⟨hx, y, hxy, hy⟩ := hxw
  have hc := H.conn
  have hid := H.identity hx.1 hx.2
  have ha2 := no_a2 x hx
  have h1 : horiz G x 1 = 0 := by omega
  have b2 : surplus G x 2 = 0 := by omega
  rw [ht3] at hid
  rw [H.excess_eq x] at ht3
  have dxh : G.dist x h = 3 := by by_contra hh; by_cases hk : G.dist x k = 3 <;> simp [hh, hk] at ht3
  have dxk : G.dist x k = 3 := by by_contra hk; by_cases hh : G.dist x h = 3 <;> simp [hh, hk] at ht3
  have cub2 : ∀ {v}, G.dist x v ≤ 2 → G.degree v = 3 := fun {v} dv =>
    H.cubic v (fun e => by subst e; omega) (fun e => by subst e; omega)
  obtain ⟨f₀, hM₀⟩ := MergedTree.exists_mtree hc cub2 h1 ha2 b2 H.no4 hb3
  obtain ⟨lh, hlh1, hlh2, hfh⟩ := hM₀.cover₃ hc dxh
  obtain ⟨lk, hlk1, hlk2, hfk⟩ := hM₀.cover₃ hc dxk
  have hlhk : lh ≠ lk := fun e => H.ne (by rw [← hfh, ← hfk, e])
  obtain ⟨hor₀, hhor_sub, hhor_nd, hhor_len, hhor_v, hhor_all⟩ := MixedHub43.horiz_extract_mtree hc hM₀
  -- Locate the W-neighbour `y` among `{f₀ 1, f₀ 2, f₀ 3}` to prove `wmask ≠ 0`!
  have dxy : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxy
  obtain ⟨b₀, hb0_1, hb0_2, hfb0⟩ : ∃ b₀, 0 < b₀ ∧ b₀ < 4 ∧ f₀ b₀ = y := by
    obtain ⟨j, hj, hmj, heq⟩ := hM₀.nbr 0 (by decide) y (hM₀.root.symm ▸ hxy)
    have hj_r : 0 < j ∧ j < 4 := by
      have : ∀ k ∈ List.range 21, ((0, k) ∈ mtree ∨ (k, 0) ∈ mtree) → 0 < k ∧ k < 4 := by decide
      exact this j (List.mem_range.mpr hj) hmj
    exact ⟨j, hj_r.1, hj_r.2, heq.symm⟩
  have hmask0_h : (mLabelMask lh >>> (b₀ - 1)) % 2 = 0 := by
    by_contra hne; have h1' : (mLabelMask lh >>> (b₀ - 1)) % 2 = 1 := by omega
    have d2 := mtree_dist_eq_two_of_mask_one hc hM₀ hb0_1 hb0_2 hlh1 hlh2 h1'
    rw [hfb0, hfh, SimpleGraph.dist_comm] at d2; have := hy.1; omega
  have hmask0_k : (mLabelMask lk >>> (b₀ - 1)) % 2 = 0 := by
    by_contra hne; have h1' : (mLabelMask lk >>> (b₀ - 1)) % 2 = 1 := by omega
    have d2 := mtree_dist_eq_two_of_mask_one hc hM₀ hb0_1 hb0_2 hlk1 hlk2 h1'
    rw [hfb0, hfk, SimpleGraph.dist_comm] at d2; have := hy.2; omega
  set wmask := 7 ^^^ (mLabelMask lh ||| mLabelMask lk)
  have hwmask_ne : wmask ≠ 0 := by
    have hfin : ∀ u ∈ mparents, ∀ v ∈ mparents, ∀ br ∈ [1, 2, 3],
        (mLabelMask u >>> (br - 1)) % 2 = 0 → (mLabelMask v >>> (br - 1)) % 2 = 0 →
        (7 ^^^ (mLabelMask u ||| mLabelMask v)) ≠ 0 := by decide +kernel
    exact hfin lh (mem_mparents_iff.mpr ⟨hlh1, hlh2⟩) lk (mem_mparents_iff.mpr ⟨hlk1, hlk2⟩)
      b₀ (by simp; omega) hmask0_h hmask0_k
  -- Every branch `b` with `(wmask &&& (1 <<< (b - 1))) ≠ 0` has `f₀ b ∈ W`, giving distinct edges to `lh` and `lk`!
  have hbit_edges : ∀ b ∈ [1, 2, 3],
      (mLabelMask lh >>> (b - 1)) % 2 = 0 → (mLabelMask lk >>> (b - 1)) % 2 = 0 →
      (∃ eh ∈ hor₀, (eh.1 = lh ∧ (mLabelMask eh.2 >>> (b - 1)) % 2 = 1 ∧ eh.2 ≠ lk) ∨
                     (eh.2 = lh ∧ (mLabelMask eh.1 >>> (b - 1)) % 2 = 1 ∧ eh.1 ≠ lk)) ∧
      (∃ ek ∈ hor₀, (ek.1 = lk ∧ (mLabelMask ek.2 >>> (b - 1)) % 2 = 1 ∧ ek.2 ≠ lh) ∨
                     (ek.2 = lk ∧ (mLabelMask ek.1 >>> (b - 1)) % 2 = 1 ∧ ek.1 ≠ lh)) := by
    intro b hb hzh hzk
    have hbr : 0 < b ∧ b < 4 := by simp at hb; omega
    have wh : 3 ≤ G.dist h (f₀ b) := hfh ▸ mtree_dist_ge_three_of_mask_zero hc hM₀ h1 hbr.1 hbr.2 hlh1 hlh2 hzh
    have wk : 3 ≤ G.dist k (f₀ b) := hfk ▸ mtree_dist_ge_three_of_mask_zero hc hM₀ h1 hbr.1 hbr.2 hlk1 hlk2 hzk
    obtain ⟨d3h, d3k⟩ := all_t3 (f₀ b) ⟨wh, wk⟩
    obtain ⟨uh, huh1, huh2, hmuh, hadjh⟩ := mtree_horiz_of_dist_three hc hM₀ h1 ha2 hbr.1 hbr.2 hlh1 hlh2 (hfh.symm ▸ d3h)
    obtain ⟨uk, huk1, huk2, hmuk, hadjk⟩ := mtree_horiz_of_dist_three hc hM₀ h1 ha2 hbr.1 hbr.2 hlk1 hlk2 (hfk.symm ▸ d3k)
    have huh_ne_h : uh ≠ lh := fun e => by rw [e] at hmuh; omega
    have huh_ne_k : uh ≠ lk := fun e => by rw [e] at hmuh; omega
    have huk_ne_k : uk ≠ lk := fun e => by rw [e] at hmuk; omega
    have huk_ne_h : uk ≠ lh := fun e => by rw [e] at hmuk; omega
    constructor
    · rcases lt_or_gt_of_ne huh_ne_h with hlt | hgt
      · exact ⟨(uh, lh), hhor_all uh lh huh1 hlt hlh2 hadjh, Or.inr ⟨rfl, hmuh, huh_ne_k⟩⟩
      · exact ⟨(lh, uh), hhor_all lh uh hlh1 hgt huh2 hadjh.symm, Or.inl ⟨rfl, hmuh, huh_ne_k⟩⟩
    · rcases lt_or_gt_of_ne huk_ne_k with hlt | hgt
      · exact ⟨(uk, lk), hhor_all uk lk huk1 hlt hlk2 hadjk, Or.inr ⟨rfl, hmuk, huk_ne_h⟩⟩
      · exact ⟨(lk, uk), hhor_all lk uk hlk1 hgt huk2 hadjk.symm, Or.inl ⟨rfl, hmuk, huk_ne_h⟩⟩
  -- Using `b₀`, get two distinct edges `eh ≠ ek` in `hor₀`, forcing `hor₀.length = 2` and `b₄ = 0`!
  obtain ⟨⟨eh, heh_m, heh_c⟩, ⟨ek, hek_m, hek_c⟩⟩ := hbit_edges b₀ (by simp; omega) hmask0_h hmask0_k
  have hehk_ne : eh ≠ ek := by
    intro eq; subst eq
    rcases heh_c with ⟨h1', _, h3'⟩ | ⟨h1', _, h3'⟩ <;> rcases hek_c with ⟨k1', _, k3'⟩ | ⟨k1', _, k3'⟩
    · exact hlhk (h1'.symm.trans k1')
    · exact h3' k1'
    · exact h3' k1'
    · exact hlhk (h1'.symm.trans k1')
  have hlen_ge2 : 2 ≤ hor₀.length := by
    classical
    have hsub : ({eh, ek} : Finset (ℕ × ℕ)) ⊆ hor₀.toFinset := by
      intro e he; simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl <;> exact List.mem_toFinset.mpr ‹_›
    have hc2 := card_le_card hsub
    rw [card_pair hehk_ne, List.toFinset_card_of_nodup hhor_nd] at hc2; exact hc2
  have h2h : hor₀.length = 2 := by omega
  have b4 : surplus G x 4 = 0 := by omega
  -- Prove `mB3T3Valid lh lk hor₀ = true`!
  have hdeg₀ : ∀ l, 10 ≤ l → l < 21 → G.degree (f₀ l) = 3 + excessOf [(lh, 1), (lk, 2)] l := by
    intro l hl1 hl2
    by_cases e1 : l = lh
    · subst e1; rw [hfh, H.dh]; simp [excessOf, Ne.symm hlhk]
    · by_cases e2 : l = lk
      · subst e2; rw [hfk, H.dk]; simp [excessOf, hlhk]
      · have nh : f₀ l ≠ h := fun e => e1 (hM₀.inj l hl2 lh hlh2 (e.trans hfh.symm))
        have nk : f₀ l ≠ k := fun e => e2 (hM₀.inj l hl2 lk hlk2 (e.trans hfk.symm))
        rw [H.cubic _ nh nk]; simp [excessOf, Ne.symm e1, Ne.symm e2]
  have hvalid₀ : mB3T3Valid lh lk hor₀ = true := by
    have hfeas : mIsFeas [(lh, 1), (lk, 2)] hor₀ [] = true :=
      MixedHub43.mIsFeas_of_mtree hM₀ (rlist := ([] : List (V × ℕ × ℕ))) hdeg₀ hhor_nd hhor_v
        List.nodup_nil (fun _ hm => by cases hm)
    have hno_hor_w : (hor₀.all fun e => (mLabelMask e.1 &&& mLabelMask e.2 &&& wmask) == 0) = true := by
      rw [List.all_eq_true]; intro e he; have hv := hhor_v e he
      rw [beq_iff_eq]; by_contra hnz
      have hfin : ∀ u ∈ mparents, ∀ v ∈ mparents, ∀ a ∈ mparents, ∀ b ∈ mparents,
          (mLabelMask a &&& mLabelMask b &&& (7 ^^^ (mLabelMask u ||| mLabelMask v))) ≠ 0 →
          ∃ br ∈ [1, 2, 3], (mLabelMask u >>> (br - 1)) % 2 = 0 ∧ (mLabelMask v >>> (br - 1)) % 2 = 0 ∧
            (mLabelMask a >>> (br - 1)) % 2 = 1 ∧ (mLabelMask b >>> (br - 1)) % 2 = 1 := by decide +kernel
      obtain ⟨br, hbr, hzh, hzk, hma, hmb⟩ := hfin lh (mem_mparents_iff.mpr ⟨hlh1, hlh2⟩)
        lk (mem_mparents_iff.mpr ⟨hlk1, hlk2⟩) e.1 (mem_mparents_iff.mpr ⟨hv.1, by omega⟩)
        e.2 (mem_mparents_iff.mpr ⟨by omega, hv.2.2.1⟩) hnz
      have hbr_r : 0 < br ∧ br < 4 := by simp at hbr; omega
      have wh := hfh ▸ mtree_dist_ge_three_of_mask_zero hc hM₀ h1 hbr_r.1 hbr_r.2 hlh1 hlh2 hzh
      have wk := hfk ▸ mtree_dist_ge_three_of_mask_zero hc hM₀ h1 hbr_r.1 hbr_r.2 hlk1 hlk2 hzk
      exact H.no_l3_edge_in_mtree_w_branch no_a2 hM₀ hbr_r.1 hbr_r.2 hv.1 (by omega) (by omega) hv.2.2.1
        hma hmb hv.2.2.2 ⟨wh, wk⟩
    have hcov_ok : ((mKBranchCov lh hor₀ &&& wmask) == wmask) = true ∧
                   ((mKBranchCov lk hor₀ &&& wmask) == wmask) = true := by
      have hlt_h := mKBranchCov_lt8_b313 lh (mem_mparents_iff.mpr ⟨hlh1, hlh2⟩) hor₀
        (fun e he => let v := hhor_v e he; ⟨v.1, by omega, by omega, v.2.2.1⟩)
      have hlt_k := mKBranchCov_lt8_b313 lk (mem_mparents_iff.mpr ⟨hlk1, hlk2⟩) hor₀
        (fun e he => let v := hhor_v e he; ⟨v.1, by omega, by omega, v.2.2.1⟩)
      have hlt_w : wmask < 8 := by
        have : ∀ u ∈ mparents, ∀ v ∈ mparents, (7 ^^^ (mLabelMask u ||| mLabelMask v)) < 8 := by decide +kernel
        exact this lh (mem_mparents_iff.mpr ⟨hlh1, hlh2⟩) lk (mem_mparents_iff.mpr ⟨hlk1, hlk2⟩)
      have hbit_hk : ∀ b ∈ [1, 2, 3], (wmask >>> (b - 1)) % 2 = 1 →
          (mKBranchCov lh hor₀ >>> (b - 1)) % 2 = 1 ∧ (mKBranchCov lk hor₀ >>> (b - 1)) % 2 = 1 := by
        intro b hb hw1
        have hbr : 0 < b ∧ b < 4 := by simp at hb; omega
        have hzero : (mLabelMask lh >>> (b - 1)) % 2 = 0 ∧ (mLabelMask lk >>> (b - 1)) % 2 = 0 := by
          have : ∀ u ∈ mparents, ∀ v ∈ mparents, ∀ br ∈ [1, 2, 3],
              ((7 ^^^ (mLabelMask u ||| mLabelMask v)) >>> (br - 1)) % 2 = 1 →
              (mLabelMask u >>> (br - 1)) % 2 = 0 ∧ (mLabelMask v >>> (br - 1)) % 2 = 0 := by decide +kernel
          exact this lh (mem_mparents_iff.mpr ⟨hlh1, hlh2⟩) lk (mem_mparents_iff.mpr ⟨hlk1, hlk2⟩) b hb hw1
        obtain ⟨⟨e₁, hm1, hc1⟩, ⟨e₂, hm2, hc2⟩⟩ := hbit_edges b hb hzero.1 hzero.2
        exact ⟨mKBranchCov_bit_one_of_edge lh hor₀ hbr.1 hbr.2 hm1 (hc1.imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩)),
               mKBranchCov_bit_one_of_edge lk hor₀ hbr.1 hbr.2 hm2 (hc2.imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩))⟩
      have hfin : ∀ c ∈ List.range 8, ∀ w ∈ List.range 8,
          ((w >>> 0) % 2 = 1 → (c >>> 0) % 2 = 1) →
          ((w >>> 1) % 2 = 1 → (c >>> 1) % 2 = 1) →
          ((w >>> 2) % 2 = 1 → (c >>> 2) % 2 = 1) →
          ((c &&& w) == w) = true := by decide
      exact ⟨hfin _ (List.mem_range.mpr hlt_h) wmask (List.mem_range.mpr hlt_w) (fun h => (hbit_hk 1 (by decide) h).1)
               (fun h => (hbit_hk 2 (by decide) h).1) (fun h => (hbit_hk 3 (by decide) h).1),
             hfin _ (List.mem_range.mpr hlt_k) wmask (List.mem_range.mpr hlt_w) (fun h => (hbit_hk 1 (by decide) h).2)
               (fun h => (hbit_hk 2 (by decide) h).2) (fun h => (hbit_hk 3 (by decide) h).2)⟩
    unfold mB3T3Valid
    have hne_b : (lh != lk) = true := bne_iff_ne.mpr hlhk
    have hw_b : ((7 ^^^ (mLabelMask lh ||| mLabelMask lk)) != 0) = true := bne_iff_ne.mpr hwmask_ne
    dsimp only [wmask] at hno_hor_w hcov_ok
    simp only [hne_b, hw_b, hfeas, hno_hor_w, hcov_ok.1, hcov_ok.2, Bool.and_self]
  -- Normalize `hor₀ = [e₁, e₂]` via `lookupB3T3_ok` and dispatch to `CertsB3T13.refuted_b3_t3`!
  match hhl : hor₀, h2h with
  | [e₁, e₂], _ =>
    have hmp_eq : MixedHub43.allMTreePairs = allMTreePairs := by decide
    have hsub2 : [e₁, e₂].Sublist allMTreePairs := by rwa [← hmp_eq]
    have m1 : e₁ ∈ allMTreePairs := hsub2.subset (by simp)
    have m2 : e₂ ∈ allMTreePairs := hsub2.subset (by simp)
    have hij := sublist_idx_lt_b313 (hmp_eq ▸ MixedHub43.allMTreePairs_nodup) hsub2
    have hej : allMTreePairs.idxOf e₂ < 55 := allMTreePairs_len ▸ List.idxOf_lt_length_of_mem m2
    set ei := allMTreePairs.idxOf e₁; set ej := allMTreePairs.idxOf e₂
    have hei : ei < 55 := lt_trans hij hej
    have hget : ∀ e ∈ allMTreePairs, allMTreePairs.getD (allMTreePairs.idxOf e) (10, 11) = e := fun e he => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_idxOf he]; rfl
    have hge1 := hget e₁ m1; have hge2 := hget e₂ m2
    have hok := lookupB3T3_ok lh lk ei ej (mem_mparents_iff.mpr ⟨hlh1, hlh2⟩)
      (mem_mparents_iff.mpr ⟨hlk1, hlk2⟩) hei hej hij (by rw [hge1, hge2]; simpa [hhl] using hvalid₀)
    rw [hge1, hge2] at hok
    set r := lookupB3T3 lh lk ei ej
    obtain ⟨hr_mem, hr_h, hr_k, hr_hm⟩ := hok
    obtain ⟨h1a, h1b, h2a, h2b, hne12, hsh_nd, hsh_v, hsn⟩ := orbitsB3T3_spec r.2 hr_mem
    have hσ := isMAut_mAut r.1
    have hM₁ := SingleHubHex41.isMTree_comp hM₀ hσ
    have hfh₁ : (f₀ ∘ mAut r.1) r.2.1 = h := by change f₀ (mAut r.1 r.2.1) = h; rw [hr_h, hfh]
    have hfk₁ : (f₀ ∘ mAut r.1) r.2.2.1 = k := by change f₀ (mAut r.1 r.2.2.1) = k; rw [hr_k, hfk]
    obtain ⟨hhor1_adj, hhor1_all⟩ := MixedHub43.mhoriz_transfer hM₀ hσ hr_hm hsh_v
      (fun d hd => (hhor_v d hd).2.2.2) hhor_all
    have hdeg₁ : ∀ l, 10 ≤ l → l < 21 → G.degree ((f₀ ∘ mAut r.1) l) = 3 + excessOf [(r.2.1, 1), (r.2.2.1, 2)] l := by
      intro l hl1 hl2
      by_cases e1' : l = r.2.1
      · subst e1'; rw [hfh₁, H.dh]; simp [excessOf, Ne.symm hne12]
      · by_cases e2' : l = r.2.2.1
        · subst e2'; rw [hfk₁, H.dk]; simp [excessOf, hne12]
        · have nh : (f₀ ∘ mAut r.1) l ≠ h := fun e => e1' (hM₁.inj l hl2 r.2.1 h1b (e.trans hfh₁.symm))
          have nk : (f₀ ∘ mAut r.1) l ≠ k := fun e => e2' (hM₁.inj l hl2 r.2.2.1 h2b (e.trans hfk₁.symm))
          rw [H.cubic _ nh nk]; simp [excessOf, Ne.symm e1', Ne.symm e2']
    have hno_fold : ∀ r', G.dist x r' = 4 → 2 ≤ nbrAt G x r' 3 → False := fun r' dr' h2' => by
      have := sub_one_le_surplus (G := G) (y := x) (i := 3) (j := 4) rfl dr'; omega
    obtain ⟨g, hgt, hEr, hE, hCl, hfar, -, -⟩ := MergedChart.exists_labels hc hM₁
      (n := 41) (near := [(r.2.1, 1), (r.2.2.1, 2)]) (hor := r.2.2.2) (rlist := [])
      hdeg₁ hsh_nd hsh_v hhor1_adj hhor1_all List.nodup_nil (fun _ hm => by cases hm)
      (fun r' dr' => by by_contra hgt; exact hno_fold r' dr' (by omega)) hsn
    exact H.false_of_chart_labels_init0 g hEr hE hCl hfar (by omega) (by omega)
      ((hgt r.2.1 h1b).trans hfh₁) ((hgt r.2.2.1 h2b).trans hfk₁) (refuted_b3_t3 r.2 hr_mem)

end Hyp

end MathProofs.ErdosGyarfas.DiameterFour.MixedHub41
