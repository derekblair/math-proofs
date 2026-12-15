import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.Basic
import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.NormalizeB3T2

/-!
# Mixed hubs at order 41: Step 4a (`b₃ = 1, t = 2`)

Assuming `no_t0` and `no_a2`, no W-root `x` has `surplus G x 3 = 1` and `t(x) = 2`
(`Hyp.no_b3_eq_1_t2`). At such an `x`, `k ∈ L₃(x)`, `h ∈ L₄(x)`, and `2 a₃ + b₄ = 3` (`1h1f` or
`0h3f`). After normalizing `k` to `{10, 11, 12, 17}` via `lookupB3T2_lk`:
* `no_a2` excludes L3 horizontal edges inside any W-branch;
* `no_b3_eq_2_of_wedge` excludes folds in W-branches `1, 2` (`mfold_count_in_w_branch`) and bounds
  W-branch `3` to `≤ 1` fold;
* `no_t0` + `mfold_labels` restrict the uncovered branch mask `miss = 7 ^^^ mKBranchCov lk hor` to
  `{0, 1, 2, 3, 4}` and force `h`'s rim mask to cover `miss`;
* `NormalizeB3T2.lookupB3T2_1h1f` / `lookupB3T2_0h3f` normalize to the `102` orbits of
  `CertsB3T2.refuted_b3t2`.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub41

open SimpleGraph Finset MergedTree MergedChart TreeChart
open MixedHub43.Defs MixedHub41.Defs CertsB3T2 NormalizeB3T2

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem or_mod2_b3t2 (a b : ℕ) : (a ||| b) % 2 = 1 ↔ a % 2 = 1 ∨ b % 2 = 1 := by
  have h0 : ∀ n : ℕ, n % 2 = 1 ↔ n.testBit 0 = true := fun n => by rw [Nat.testBit_zero]; simp
  rw [h0, h0, h0, Nat.testBit_or, Bool.or_eq_true]

private theorem orbitsB3T2_spec : ∀ o ∈ orbitsB3T2,
    10 ≤ o.1 ∧ o.1 < 21 ∧
    o.2.1.Nodup ∧ (∀ e ∈ o.2.1, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 21) ∧
    o.2.2.Nodup ∧ (∀ e ∈ o.2.2, 11 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 21) ∧
    21 + o.2.2.length + (MergedChart.freshSlots [(o.1, 2)] o.2.1 o.2.2).length = 41 := by
  decide +kernel

private theorem orbitsB3T2_fold_mask : ∀ o ∈ orbitsB3T2,
    ∀ f ∈ o.2.2, mLabelMask f.1 = mLabelMask f.2 := by decide +kernel

private theorem mtree_lt_21 : ∀ e ∈ mtree, e.1 < 21 ∧ e.2 < 21 := by decide

private theorem mRimMask_of_mem_E {near hor folds : List (ℕ × ℕ)}
    (hhor : ∀ e ∈ hor, e.1 < 21 ∧ e.2 < 21)
    (hfold_m : ∀ f ∈ folds, mLabelMask f.1 = mLabelMask f.2)
    {l q : ℕ} (hl : l < 21) (hq : 21 ≤ q)
    (he : (l, q) ∈ MergedChart.E near hor folds ∨ (q, l) ∈ MergedChart.E near hor folds) :
    mLabelMask l = mRimMask near hor folds q := by
  have hmem_E : ∀ e ∈ MergedChart.E near hor folds,
      (e.1 < 21 ∧ e.2 < 21) ∨
      (∃ (k : ℕ) (hk : k < folds.length), e.2 = 21 + k ∧
        (e.1 = (folds[k]'hk).1 ∨ e.1 = (folds[k]'hk).2)) ∨
      (∃ (k : ℕ) (hk : k < (MergedChart.freshSlots near hor folds).length),
        e.2 = 21 + folds.length + k ∧
        e.1 = ((MergedChart.freshSlots near hor folds)[k]'hk).1) := by
    intro e heE
    simp only [MergedChart.E, List.mem_append] at heE
    rcases heE with ((hm | hh) | hfd) | hfr
    · exact Or.inl (mtree_lt_21 e hm)
    · exact Or.inl (hhor e hh)
    · right; left
      simp only [MergedChart.foldEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
        or_false] at hfd
      obtain ⟨⟨⟨u, v⟩, k⟩, hk, hEq⟩ := hfd
      have hzk := List.mem_zipIdx hk
      simp only [Nat.zero_add, Nat.sub_zero] at hzk
      obtain ⟨_, hk', hfk⟩ := hzk
      refine ⟨k, hk', ?_, ?_⟩
      · rcases hEq with rfl | rfl <;> rfl
      · rcases hEq with rfl | rfl
        · left; simp [← hfk]
        · right; simp [← hfk]
    · right; right
      simp only [MergedChart.freshEdges, List.mem_map] at hfr
      obtain ⟨⟨⟨p, j⟩, k⟩, hk, hEq⟩ := hfr
      have hzk := List.mem_zipIdx hk
      simp only [Nat.zero_add, Nat.sub_zero] at hzk
      obtain ⟨_, hk', hfk⟩ := hzk
      subst hEq
      exact ⟨k, hk', rfl, by simp [← hfk]⟩
  have hlq : (l, q) ∈ MergedChart.E near hor folds := by
    rcases he with h1 | h2
    · exact h1
    · rcases hmem_E (q, l) h2 with ⟨h1, _⟩ | ⟨k, _, h2', _⟩ | ⟨k, _, h2', _⟩ <;> omega
  rcases hmem_E (l, q) hlq with ⟨_, hlt⟩ | ⟨k, hk, hqk, hlu⟩ | ⟨k, hk, hqk, hlp⟩
  · omega
  · unfold mRimMask
    have h1 : ¬(q < 21) := by omega
    have hsub : q - 21 = k := by omega
    simp only [h1, ↓reduceIte, hsub, hk, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk, Option.getD_some]
    dsimp only at hlu
    rcases hlu with rfl | rfl
    · rfl
    · exact (hfold_m (folds[k]'hk) (List.getElem_mem hk)).symm
  · unfold mRimMask
    have h1 : ¬(q < 21) := by omega
    have h2 : ¬(q - 21 < folds.length) := by omega
    have hsub : q - 21 - folds.length = k := by omega
    simp only [h1, ↓reduceIte, h2, hsub, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk, Option.getD_some]
    dsimp only at hlp
    rw [hlp]

private theorem orbitsB3T2_edge_mask : ∀ o ∈ orbitsB3T2,
    ∀ l ∈ mparents, ∀ q ∈ mAllRim 41,
      ((l, q) ∈ MergedChart.E [(o.1, 2)] o.2.1 o.2.2 ∨ (q, l) ∈ MergedChart.E [(o.1, 2)] o.2.1 o.2.2) →
      mLabelMask l = mRimMask [(o.1, 2)] o.2.1 o.2.2 q := by
  intro o ho l hl q hq he
  obtain ⟨_, _, _, hhor, _, _, _⟩ := orbitsB3T2_spec o ho
  have hl' := mem_mparents_iff.mp hl
  have hq' : 21 ≤ q := by
    simp only [mAllRim, List.mem_map, List.mem_range] at hq
    obtain ⟨a, _, rfl⟩ := hq; omega
  exact mRimMask_of_mem_E (fun e he' => let v := hhor e he'; ⟨by omega, v.2.2⟩)
    (orbitsB3T2_fold_mask o ho) hl'.2 hq' he

private theorem sublist_idx_lt_b3t2 {α : Type*} [DecidableEq α] {xs : List α} (hnd : xs.Nodup)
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

private theorem mKBranchCov_lt8 (lk : ℕ) (hlk : lk ∈ mparents) (hor : List (ℕ × ℕ))
    (hhor : ∀ e ∈ hor, 10 ≤ e.1 ∧ e.1 < 21 ∧ 10 ≤ e.2 ∧ e.2 < 21) :
    mKBranchCov lk hor < 8 := by
  have hor_lt : ∀ a c, a < 8 → c < 8 → (a ||| c) < 8 := fun a c ha hc' => by
    have : ∀ x ∈ List.range 8, ∀ y ∈ List.range 8, (x ||| y) < 8 := by decide
    exact this a (List.mem_range.mpr ha) c (List.mem_range.mpr hc')
  have hm_lt : ∀ u ∈ mparents, mLabelMask u < 8 := by decide
  have hfold : ∀ (es : List (ℕ × ℕ)) (acc : ℕ), acc < 8 →
      (∀ e ∈ es, 10 ≤ e.1 ∧ e.1 < 21 ∧ 10 ≤ e.2 ∧ e.2 < 21) →
      es.foldl (fun m e =>
        let m1 := if e.1 = lk then m ||| mLabelMask e.2 else m
        if e.2 = lk then m1 ||| mLabelMask e.1 else m1) acc < 8 := by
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
  exact hfold hor _ (hm_lt lk hlk) hhor

private theorem mKBranchCov_bit_zero_imp (lk : ℕ) (hor : List (ℕ × ℕ))
    {b : ℕ} (_hb : 0 < b) (_hb' : b < 4)
    (hz : (mKBranchCov lk hor >>> (b - 1)) % 2 = 0) :
    (mLabelMask lk >>> (b - 1)) % 2 = 0 ∧
    ∀ e ∈ hor, (e.1 = lk → (mLabelMask e.2 >>> (b - 1)) % 2 = 0) ∧
               (e.2 = lk → (mLabelMask e.1 >>> (b - 1)) % 2 = 0) := by
  have hbit_or : ∀ a c : ℕ, (a >>> (b - 1)) % 2 = 1 → ((a ||| c) >>> (b - 1)) % 2 = 1 := fun a c ha => by
    rw [Nat.shiftRight_or_distrib, or_mod2_b3t2]; exact Or.inl ha
  have hfold_mono : ∀ (es : List (ℕ × ℕ)) (acc : ℕ), (acc >>> (b - 1)) % 2 = 1 →
      ((es.foldl (fun m e =>
        let m1 := if e.1 = lk then m ||| mLabelMask e.2 else m
        if e.2 = lk then m1 ||| mLabelMask e.1 else m1) acc) >>> (b - 1)) % 2 = 1 := by
    intro es; induction es with
    | nil => intro acc h; exact h
    | cons e rest ih =>
      intro acc h; apply ih; dsimp only; split_ifs
      · exact hbit_or _ _ (hbit_or _ _ h)
      · exact hbit_or _ _ h
      · exact hbit_or _ _ h
      · exact h
  have hfold_hit : ∀ (es : List (ℕ × ℕ)) (acc : ℕ) (e : ℕ × ℕ), e ∈ es →
      ((e.1 = lk ∧ (mLabelMask e.2 >>> (b - 1)) % 2 = 1) ∨
       (e.2 = lk ∧ (mLabelMask e.1 >>> (b - 1)) % 2 = 1)) →
      ((es.foldl (fun m e =>
        let m1 := if e.1 = lk then m ||| mLabelMask e.2 else m
        if e.2 = lk then m1 ||| mLabelMask e.1 else m1) acc) >>> (b - 1)) % 2 = 1 := by
    intro es; induction es with
    | nil => intro _ _ hm; cases hm
    | cons hd tl ih =>
      intro acc e hm hc; simp only [List.foldl_cons]
      rcases List.mem_cons.mp hm with rfl | htl
      · apply hfold_mono
        rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [h1, ↓reduceIte]
          have hb1 : ((acc ||| mLabelMask e.2) >>> (b - 1)) % 2 = 1 := by
            rw [Nat.shiftRight_or_distrib, or_mod2_b3t2]; exact Or.inr h2
          split_ifs; exact hbit_or _ _ hb1; exact hb1
        · simp only [h1, ↓reduceIte]
          rw [Nat.shiftRight_or_distrib, or_mod2_b3t2]; exact Or.inr h2
      · exact ih _ e htl hc
  refine ⟨?_, fun e he => ⟨fun h1 => ?_, fun h2 => ?_⟩⟩
  · by_contra hne; have h1 : (mLabelMask lk >>> (b - 1)) % 2 = 1 := by omega
    have := hfold_mono hor (mLabelMask lk) h1; unfold mKBranchCov at hz; omega
  · by_contra hne; have hm1 : (mLabelMask e.2 >>> (b - 1)) % 2 = 1 := by omega
    have := hfold_hit hor (mLabelMask lk) e he (Or.inl ⟨h1, hm1⟩); unfold mKBranchCov at hz; omega
  · by_contra hne; have hm1 : (mLabelMask e.1 >>> (b - 1)) % 2 = 1 := by omega
    have := hfold_hit hor (mLabelMask lk) e he (Or.inr ⟨h2, hm1⟩); unfold mKBranchCov at hz; omega

variable {h k : V}

namespace Hyp

variable (H : Hyp G h k)
include H

/-- **Step 4a (`b₃ = 1, t = 2`).** Assuming `no_t0` and `no_a2`, no W-root has `b₃ = 1` and `t = 2`. -/
theorem no_b3_eq_1_t2
    (no_t0 : ∀ w : V, H.IsW w → 1 ≤ ∑ u ∈ layer G w 3, (G.degree u - 3))
    (no_a2 : ∀ w : V, H.IsW w → horiz G w 2 = 0)
    {x : V} (hx : H.IsW x)
    (hb3 : surplus G x 3 = 1) (ht2 : ∑ u ∈ layer G x 3, (G.degree u - 3) = 2) : False := by
  have hc := H.conn
  have hid := H.identity hx.1 hx.2
  have ha2 := no_a2 x hx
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
  obtain ⟨f₀, hM₀⟩ := MergedTree.exists_mtree hc cub2 h1 ha2 b2 H.no4 hb3
  obtain ⟨lk₀, hlk01, hlk02, hfk₀⟩ := hM₀.cover₃ hc dxk
  have hlk_ok := lookupB3T2_lk_ok lk₀ (mem_mparents_iff.mpr ⟨hlk01, hlk02⟩)
  set rlk := lookupB3T2_lk lk₀
  set lk := rlk.2
  have hlk_mem : lk ∈ [10, 11, 12, 17] := hlk_ok.1
  have hlk_rng : 10 ≤ lk ∧ lk < 21 := by simp at hlk_mem; omega
  have hσ₀ := isMAut_mAut rlk.1
  have hM₁ := SingleHubHex41.isMTree_comp hM₀ hσ₀
  set f₁ := f₀ ∘ mAut rlk.1
  have hfk₁ : f₁ lk = k := by change f₀ (mAut rlk.1 lk) = k; rw [hlk_ok.2, hfk₀]
  obtain ⟨hor₁, hhor_sub, hhor_nd, hhor_len, hhor_v, hhor_all⟩ := MixedHub43.horiz_extract_mtree hc hM₁
  obtain ⟨rlist₁, hr_sub, hr_nd, hr_len, hr_v, -⟩ := MixedHub43.fold_extract_mtree hc hM₁ H.no4 H.no8
  -- Helper: in any `IsMTree` with `f lk = k`, any branch `b` uncovered by `mKBranchCov lk hor`
  -- forces an L3 neighbour of `h` in branch `b`!
  have h_nbr_of_miss : ∀ (f : ℕ → V) (hM : IsMTree G x f) (hor : List (ℕ × ℕ))
      (hfk : f lk = k)
      (hhor_all' : ∀ a b, 10 ≤ a → a < b → b < 21 → G.Adj (f a) (f b) → (a, b) ∈ hor)
      {b : ℕ} (hb : 0 < b) (hb' : b < 4) (hcov0 : (mKBranchCov lk hor >>> (b - 1)) % 2 = 0),
      ∃ l, 10 ≤ l ∧ l < 21 ∧ (mLabelMask l >>> (b - 1)) % 2 = 1 ∧ G.Adj (f l) h := by
    intro f hM hor hfk hhor_all' b hb hb' hcov0
    obtain ⟨hmk0, hno_e⟩ := mKBranchCov_bit_zero_imp lk hor hb hb' hcov0
    have db : G.dist x (f b) = 1 := by rw [hM.dist b (by omega)]; exact lay_one b (by omega) hb hb'
    have wh : 3 ≤ G.dist h (f b) := by
      have t := dist_le_dist_add hc x (f b) h; rw [db] at t; rw [SimpleGraph.dist_comm (u := h)]; omega
    have wk : 3 ≤ G.dist k (f b) := hfk ▸ mtree_dist_ge_three_of_mask_zero hc hM h1 hb hb' hlk_rng.1 hlk_rng.2 hmk0
    have ht := no_t0 (f b) ⟨wh, wk⟩; rw [H.excess_eq] at ht
    have hnk3 : G.dist (f b) k ≠ 3 := fun d3 => by
      obtain ⟨l, hl1, hl2, hml, hadj⟩ := mtree_horiz_of_dist_three hc hM h1 ha2 hb hb' hlk_rng.1 hlk_rng.2 (hfk.symm ▸ d3)
      have hne : l ≠ lk := fun e => by rw [e] at hml; omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := (hno_e (l, lk) (hhor_all' l lk hl1 hlt hlk_rng.2 hadj)).2 rfl; dsimp only at this; omega
      · have := (hno_e (lk, l) (hhor_all' lk l hlk_rng.1 hgt hl2 hadj.symm)).1 rfl; dsimp only at this; omega
    have hdh3 : G.dist (f b) h = 3 := by by_contra hh; simp [hh, hnk3] at ht
    exact mtree_rim_parent_in_branch hc hM hb hb' dxh hdh3
  -- Prove `mB3T2Valid lk hor₁ (rlist₁.map Prod.snd) = true`!
  have hdeg₁ : ∀ l, 10 ≤ l → l < 21 → G.degree (f₁ l) = 3 + excessOf [(lk, 2)] l := by
    intro l hl1 hl2
    by_cases elk : l = lk
    · subst elk; rw [hfk₁, H.dk]; simp [excessOf]
    · have nh : f₁ l ≠ h := fun e => by have := hM₁.dist_three hl1 hl2; rw [e] at this; omega
      have nk : f₁ l ≠ k := fun e => elk (hM₁.inj l hl2 lk hlk_rng.2 (e.trans hfk₁.symm))
      rw [H.cubic _ nh nk]; simp [excessOf, Ne.symm elk]
  have hvalid₁ : mB3T2Valid lk hor₁ (rlist₁.map Prod.snd) = true := by
    have hfeas := MixedHub43.mIsFeas_of_mtree hM₁ hdeg₁ hhor_nd hhor_v hr_nd
      (fun t ht => let hv := hr_v t ht; ⟨hv.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2⟩)
    have hnd_f := H.hasDisjointFoldsMTree_eq_false hM₁ hr_nd
      (fun t ht => let hv := hr_v t ht; ⟨hv.1, hv.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2⟩)
    have w_of_bit : ∀ b, 0 < b → b < 4 → ((7 ^^^ mLabelMask lk) &&& (1 <<< (b - 1))) ≠ 0 → H.IsW (f₁ b) := by
      intro b hb hb' hnz
      have hmk0 : (mLabelMask lk >>> (b - 1)) % 2 = 0 := by
        have hfin : ∀ u ∈ mparents, ∀ br ∈ [1, 2, 3],
            ((7 ^^^ mLabelMask u) &&& (1 <<< (br - 1))) ≠ 0 → (mLabelMask u >>> (br - 1)) % 2 = 0 := by decide +kernel
        exact hfin lk (mem_mparents_iff.mpr hlk_rng) b (by simp; omega) hnz
      have db : G.dist x (f₁ b) = 1 := by rw [hM₁.dist b (by omega)]; exact lay_one b (by omega) hb hb'
      have wh : 3 ≤ G.dist h (f₁ b) := by
        have t := dist_le_dist_add hc x (f₁ b) h; rw [db] at t; rw [SimpleGraph.dist_comm (u := h)]; omega
      have wk : 3 ≤ G.dist k (f₁ b) := hfk₁ ▸ mtree_dist_ge_three_of_mask_zero hc hM₁ h1 hb hb' hlk_rng.1 hlk_rng.2 hmk0
      exact ⟨wh, wk⟩
    have hno_hor_w : (hor₁.all fun e => (mLabelMask e.1 &&& mLabelMask e.2 &&& (7 ^^^ mLabelMask lk)) == 0) = true := by
      rw [List.all_eq_true]; intro e he
      have hv := hhor_v e he
      rw [beq_iff_eq]; by_contra hnz
      have hfin : ∀ u ∈ mparents, ∀ a ∈ mparents, ∀ b ∈ mparents,
          (mLabelMask a &&& mLabelMask b &&& (7 ^^^ mLabelMask u)) ≠ 0 →
          ∃ br ∈ [1, 2, 3], ((7 ^^^ mLabelMask u) &&& (1 <<< (br - 1))) ≠ 0 ∧
            (mLabelMask a >>> (br - 1)) % 2 = 1 ∧ (mLabelMask b >>> (br - 1)) % 2 = 1 := by decide +kernel
      obtain ⟨br, hbr, hwb, hma, hmb⟩ := hfin lk (mem_mparents_iff.mpr hlk_rng)
        e.1 (mem_mparents_iff.mpr ⟨hv.1, by omega⟩) e.2 (mem_mparents_iff.mpr ⟨by omega, hv.2.2.1⟩) hnz
      have hbr_r : 0 < br ∧ br < 4 := by simp at hbr; omega
      exact H.no_l3_edge_in_mtree_w_branch no_a2 hM₁ hbr_r.1 hbr_r.2 hv.1 (by omega) (by omega) hv.2.2.1
        hma hmb hv.2.2.2 (w_of_bit br hbr_r.1 hbr_r.2 hwb)
    have hfc1 : (if ((7 ^^^ mLabelMask lk) &&& 1) != 0 then foldCountMTree (rlist₁.map Prod.snd) 1 == 0
        else decide (foldCountMTree (rlist₁.map Prod.snd) 1 ≤ 2)) = true := by
      split_ifs with hw1
      · simp only [bne_iff_ne, ne_eq] at hw1
        have := (H.mfold_count_in_w_branch no_t0 hM₁ hx h1 ha2 b2 hr_nd
          (fun t ht => let hv := hr_v t ht; ⟨hv.1, hv.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2⟩)
          (by decide) (by decide) (w_of_bit 1 (by decide) (by decide) hw1)).1 (by decide)
        simpa using this
      · exact decide_eq_true (foldCountMTree_le_two hr_sub hnd_f 1)
    have hfc2 : (if ((7 ^^^ mLabelMask lk) &&& 2) != 0 then foldCountMTree (rlist₁.map Prod.snd) 2 == 0
        else decide (foldCountMTree (rlist₁.map Prod.snd) 2 ≤ 2)) = true := by
      split_ifs with hw2
      · simp only [bne_iff_ne, ne_eq] at hw2
        have := (H.mfold_count_in_w_branch no_t0 hM₁ hx h1 ha2 b2 hr_nd
          (fun t ht => let hv := hr_v t ht; ⟨hv.1, hv.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2⟩)
          (by decide) (by decide) (w_of_bit 2 (by decide) (by decide) hw2)).1 (by decide)
        simpa using this
      · exact decide_eq_true (foldCountMTree_le_two hr_sub hnd_f 2)
    have hfc3 : (if ((7 ^^^ mLabelMask lk) &&& 4) != 0 then decide (foldCountMTree (rlist₁.map Prod.snd) 3 ≤ 1)
        else decide (foldCountMTree (rlist₁.map Prod.snd) 3 ≤ 2)) = true := by
      split_ifs with hw3
      · simp only [bne_iff_ne, ne_eq] at hw3
        exact decide_eq_true (H.mfold_count_in_w_branch no_t0 hM₁ hx h1 ha2 b2 hr_nd
          (fun t ht => let hv := hr_v t ht; ⟨hv.1, hv.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2⟩)
          (by decide) (by decide) (w_of_bit 3 (by decide) (by decide) hw3)).2
      · exact decide_eq_true (foldCountMTree_le_two hr_sub hnd_f 3)
    have hmiss : let miss := 7 ^^^ mKBranchCov lk hor₁
        (miss == 0 || miss == 1 || miss == 2 || miss == 3 || miss == 4) = true := by
      set cov := mKBranchCov lk hor₁
      have hcov_lt : cov < 8 := mKBranchCov_lt8 lk (mem_mparents_iff.mpr hlk_rng) hor₁
        (fun e he => let v := hhor_v e he; ⟨v.1, by omega, by omega, v.2.2.1⟩)
      by_contra hbad
      have h567 : (7 ^^^ cov) = 5 ∨ (7 ^^^ cov) = 6 ∨ (7 ^^^ cov) = 7 := by
        have : ∀ c < 8, ¬(((7 ^^^ c) == 0 || (7 ^^^ c) == 1 || (7 ^^^ c) == 2 || (7 ^^^ c) == 3 || (7 ^^^ c) == 4) = true) →
            (7 ^^^ c) = 5 ∨ (7 ^^^ c) = 6 ∨ (7 ^^^ c) = 7 := by decide
        exact this cov hcov_lt hbad
      have hc3 : (cov >>> 2) % 2 = 0 := by
        have : ∀ c < 8, ((7 ^^^ c) = 5 ∨ (7 ^^^ c) = 6 ∨ (7 ^^^ c) = 7) → (c >>> 2) % 2 = 0 := by decide
        exact this cov hcov_lt h567
      obtain ⟨lc, hlc1, hlc2, hmc, hac⟩ := h_nbr_of_miss f₁ hM₁ hor₁ hfk₁ hhor_all (b := 3) (by decide) (by decide) hc3
      have h12 : (cov >>> 0) % 2 = 0 ∨ (cov >>> 1) % 2 = 0 := by
        have : ∀ c < 8, ((7 ^^^ c) = 5 ∨ (7 ^^^ c) = 6 ∨ (7 ^^^ c) = 7) →
            (c >>> 0) % 2 = 0 ∨ (c >>> 1) % 2 = 0 := by decide
        exact this cov hcov_lt h567
      have hcontr : ∀ bo ∈ [1, 2], (cov >>> (bo - 1)) % 2 = 0 → False := by
        intro bo hbo hzb
        have hbo_r : 0 < bo ∧ bo < 4 := by simp at hbo; omega
        obtain ⟨lo, hlo1, hlo2, hmo, hao⟩ := h_nbr_of_miss f₁ hM₁ hor₁ hfk₁ hhor_all hbo_r.1 hbo_r.2 hzb
        have hfin : ∀ br ∈ [1, 2], ∀ a ∈ mparents, ∀ b ∈ mparents,
            (mLabelMask a >>> (br - 1)) % 2 = 1 → (mLabelMask b >>> 2) % 2 = 1 →
            a ≠ b ∧ (a ≠ 10 → manc a ≠ manc b) := by decide +kernel
        have hne := hfin bo hbo lo (mem_mparents_iff.mpr ⟨hlo1, hlo2⟩) lc (mem_mparents_iff.mpr ⟨hlc1, hlc2⟩) hmo hmc
        have hml := MixedHub43.mfold_labels H.no4 H.no8 hM₁ dxh hlo1 hlo2 hlc1 hlc2 hne.1 hao.symm hac.symm
        exact hne.2 (by omega) hml.2.2.1
      rcases h12 with hz1 | hz2
      · exact hcontr 1 (by decide) hz1
      · exact hcontr 2 (by decide) hz2
    unfold mB3T2Valid
    simp only [hfeas, hnd_f, Bool.not_false, Bool.true_and, hno_hor_w, hfc1, hfc2, hfc3, hmiss]
  -- Shared dispatcher once `(code, o ∈ orbitsB3T2)` is obtained!
  have dispatch : ∀ (code : ℕ) (o : B3T2Orb),
      o ∈ orbitsB3T2 → o.1 = lk → mAut code lk = lk →
      mapsEdgeSet (mAut code) o.2.1 hor₁ = true →
      mapsEdgeSet (mAut code) o.2.2 (rlist₁.map Prod.snd) = true → False := by
    intro code o ho_mem ho_lk hfix_lk ho_hm ho_fm
    obtain ⟨_, _, hsh_nd, hsh_v, hsf_nd, hsf_v, hsn⟩ := orbitsB3T2_spec o ho_mem
    have hσ := isMAut_mAut code
    have hM₂ := SingleHubHex41.isMTree_comp hM₁ hσ
    set f₂ := f₁ ∘ mAut code
    have hfk₂ : f₂ lk = k := by change f₁ (mAut code lk) = k; rw [hfix_lk, hfk₁]
    obtain ⟨hhor2_adj, hhor2_all⟩ := MixedHub43.mhoriz_transfer hM₁ hσ ho_hm hsh_v
      (fun d hd => (hhor_v d hd).2.2.2) hhor_all
    obtain ⟨rlist₂, hsnd₂, hnd₂, hv₂⟩ := MixedHub43.mfold_transfer hM₁ hσ hsf_v hr_nd
      (fun t ht => let hv := hr_v t ht; ⟨hv.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2⟩)
      ho_fm hsf_nd
    have hdeg₂ : ∀ l, 10 ≤ l → l < 21 → G.degree (f₂ l) = 3 + excessOf [(lk, 2)] l := by
      intro l hl1 hl2
      by_cases elk : l = lk
      · subst elk; rw [hfk₂, H.dk]; simp [excessOf]
      · have nh : f₂ l ≠ h := fun e => by have := hM₂.dist_three hl1 hl2; rw [e] at this; omega
        have nk : f₂ l ≠ k := fun e => elk (hM₂.inj l hl2 lk hlk_rng.2 (e.trans hfk₂.symm))
        rw [H.cubic _ nh nk]; simp [excessOf, Ne.symm elk]
    have hn41 : 21 + rlist₂.length + (MergedChart.freshSlots [(lk, 2)] o.2.1 (rlist₂.map Prod.snd)).length = 41 := by
      rw [show rlist₂.length = o.2.2.length by rw [← List.length_map Prod.snd, hsnd₂], hsnd₂, ← ho_lk]; exact hsn
    obtain ⟨g, hgt, hEr, hE, hCl, hfar, hsurj, -⟩ := MergedChart.exists_labels hc hM₂
      (n := 41) (near := [(lk, 2)]) (hor := o.2.1) (rlist := rlist₂)
      hdeg₂ hsh_nd hsh_v hhor2_adj hhor2_all hnd₂ hv₂
      (fun r' dr' => MixedHub43.nbrAt_le_two_of_mtree hc hM₂ H.no4 H.no8 dr') hn41
    rw [hsnd₂] at hEr hE hCl
    obtain ⟨ph, hph1, hph2, hgph⟩ := hsurj h dxh
    have hph_m : ph ∈ mAllRim 41 := List.mem_map.mpr ⟨ph - 21, List.mem_range.mpr (by omega), by omega⟩
    -- Prove `(mRimMask [(lk, 2)] o.2.1 o.2.2 ph &&& (7 ^^^ mKBranchCov lk o.2.1)) == (7 ^^^ mKBranchCov lk o.2.1)`!
    have hmask : ((mRimMask [(lk, 2)] o.2.1 o.2.2 ph &&& (7 ^^^ mKBranchCov lk o.2.1)) ==
        (7 ^^^ mKBranchCov lk o.2.1)) = true := by
      set rm := mRimMask [(lk, 2)] o.2.1 o.2.2 ph
      set cov := mKBranchCov lk o.2.1
      have hrm_lt : rm < 8 := by
        dsimp only [rm, mRimMask, MixedHub43.Defs.mLabelMask]; split_ifs <;> decide
      have hcov_lt : cov < 8 := mKBranchCov_lt8 lk (mem_mparents_iff.mpr hlk_rng) o.2.1
        (fun e he => let v := hsh_v e he; ⟨v.1, by omega, by omega, v.2.2⟩)
      have hbit : ∀ b ∈ [1, 2, 3], (cov >>> (b - 1)) % 2 = 0 → (rm >>> (b - 1)) % 2 = 1 := by
        intro b hb hz
        have hbr : 0 < b ∧ b < 4 := by simp at hb; omega
        obtain ⟨lb, hlb1, hlb2, hmlb, hal⟩ := h_nbr_of_miss f₂ hM₂ o.2.1 hfk₂ hhor2_all hbr.1 hbr.2 hz
        have hal' : G.Adj (g lb) h := by rw [hgt lb hlb2]; exact hal
        obtain ⟨j, hj_e, hj_eq⟩ := hCl lb (List.mem_range.mpr hlb2) h hal'
        have hb_bij := Completion.bijective_of_labelling g hEr hCl hfar (by omega) H.diam H.card
        have hj_lt : j < 41 := by rcases hj_e with h' | h'; exact (hEr _ h').2; exact (hEr _ h').1
        have ej : j = ph := congrArg Fin.val (hb_bij.1 (a₁ := ⟨j, hj_lt⟩) (a₂ := ⟨ph, hph2⟩) (hj_eq.symm.trans hgph.symm))
        rw [ej] at hj_e
        have heq_m := orbitsB3T2_edge_mask o ho_mem lb (mem_mparents_iff.mpr ⟨hlb1, hlb2⟩) ph hph_m (ho_lk.symm ▸ hj_e)
        rw [ho_lk] at heq_m
        dsimp only [rm]
        rwa [← heq_m]
      have hfin : ∀ r ∈ List.range 8, ∀ c ∈ List.range 8,
          ((c >>> 0) % 2 = 0 → (r >>> 0) % 2 = 1) →
          ((c >>> 1) % 2 = 0 → (r >>> 1) % 2 = 1) →
          ((c >>> 2) % 2 = 0 → (r >>> 2) % 2 = 1) →
          ((r &&& (7 ^^^ c)) == (7 ^^^ c)) = true := by decide
      exact hfin rm (List.mem_range.mpr hrm_lt) cov (List.mem_range.mpr hcov_lt) (hbit 1 (by decide)) (hbit 2 (by decide)) (hbit 3 (by decide))
    have ho_eq : (lk, o.2.1, o.2.2) = o := by rw [← ho_lk]
    have hmem' : (lk, o.2.1, o.2.2) ∈ orbitsB3T2 := ho_eq.symm ▸ ho_mem
    exact H.false_of_chart_labels_init0_swap g hEr hE hCl hfar hph2 (by omega) hgph
      ((hgt lk hlk_rng.2).trans hfk₂) (refuted_b3t2 lk o.2.1 o.2.2 hmem' ph hph_m hmask)
  -- `2 * hor₁.length + rlist₁.length = 3`, so either `(1, 1)` or `(0, 3)`!
  have hsum3 : 2 * hor₁.length + rlist₁.length = 3 := by omega
  by_cases h1h : hor₁.length = 1
  · -- `1h1f`
    have hr1 : rlist₁.length = 1 := by omega
    match hhl : hor₁, h1h, hrl : rlist₁, hr1 with
    | [e], _, [t₀], _ =>
      have he := hhor_v e (by simp); have hv0 := hr_v t₀ (by simp)
      have hmp_eq : MixedHub43.allMTreePairs = allMTreePairs := by decide
      have he_m : e ∈ allMTreePairs := hmp_eq ▸ MixedHub43.mem_allMTreePairs_iff.mpr ⟨he.1, he.2.1, he.2.2.1⟩
      have hok := lookupB3T2_1h1f_ok lk hlk_mem e he_m t₀.2 hv0.2.1 (by simpa using hvalid₁)
      set r := lookupB3T2_1h1f lk e.1 e.2 t₀.2.1 t₀.2.2
      exact dispatch r.1 r.2 hok.1 hok.2.1 hok.2.2.1 hok.2.2.2.1 (by simpa using hok.2.2.2.2)
  · -- `0h3f`
    have h0h : hor₁.length = 0 := by omega
    have hh_nil : hor₁ = [] := List.eq_nil_of_length_eq_zero h0h
    have hr3 : rlist₁.length = 3 := by omega
    match hrl : rlist₁, hr3 with
    | [t₁, t₂, t₃], _ =>
      rw [hh_nil] at hvalid₁
      have hsub3 : [t₁.2, t₂.2, t₃.2].Sublist validMFolds := by simpa using hr_sub
      have hvf_nd := MixedHub43.validMFolds_nodup
      have hvf_len : validMFolds.length = 8 := by decide
      have m1 : t₁.2 ∈ validMFolds := hsub3.subset (by simp)
      have m2 : t₂.2 ∈ validMFolds := hsub3.subset (by simp)
      have m3 : t₃.2 ∈ validMFolds := hsub3.subset (by simp)
      have hij := sublist_idx_lt_b3t2 hvf_nd ((List.Sublist.cons_cons t₁.2 (List.Sublist.cons_cons t₂.2 (List.nil_sublist [t₃.2]))).trans hsub3)
      have hjk := sublist_idx_lt_b3t2 hvf_nd ((List.Sublist.cons t₁.2 (List.Sublist.cons_cons t₂.2 (List.Sublist.cons_cons t₃.2 .slnil))).trans hsub3)
      have hk8 : validMFolds.idxOf t₃.2 < 8 := hvf_len ▸ List.idxOf_lt_length_of_mem m3
      set i := validMFolds.idxOf t₁.2; set j := validMFolds.idxOf t₂.2; set k' := validMFolds.idxOf t₃.2
      have hget : ∀ e ∈ validMFolds, validMFolds.getD (validMFolds.idxOf e) (11, 12) = e := fun e he => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_idxOf he]; rfl
      have hgi := hget t₁.2 m1; have hgj := hget t₂.2 m2; have hgk := hget t₃.2 m3
      have hok := lookupB3T2_0h3f_ok lk hlk_mem i (List.mem_range.mpr (by omega))
        j (List.mem_range.mpr (by omega)) k' (List.mem_range.mpr hk8) hij hjk
        (by rw [hgi, hgj, hgk]; simpa using hvalid₁)
      rw [hgi, hgj, hgk] at hok
      set r := lookupB3T2_0h3f lk i j k'
      exact dispatch r.1 r.2 hok.1 hok.2.1 hok.2.2.1 (by simp [hh_nil, hok.2.2.2.1, mapsEdgeSet])
        (by simpa using hok.2.2.2.2)

end Hyp

end MathProofs.ErdosGyarfas.DiameterFour.MixedHub41
