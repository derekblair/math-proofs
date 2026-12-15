import MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.Basic
import MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.NormalizeB3

/-!
# Mixed hubs at order 43: Step 3 (`b₃ = 1`, cases `t = 2` and `t = 3`)

Assuming `no_t0` and `no_a2`, no W-root `x` has `surplus G x 3 = 1` with `t ∈ {2, 3}`:
* `Hyp.no_b3_t2` (`t = 2`, `k ∈ L₃(x)`, `h ∈ L₄(x)`, `horiz₃ = 0`, `b₄ = 1`):
  * `k = f 10`: branch `3` forces `h` into `mBranchCRim` (`ref_b3_t2_h10_11_12`, `ref_b3_t2_h10_17_19`);
  * `k ∈ {f 17..f 20}`: normalizes to `k = f 17`; branches `1` and `2` both force `h` adjacent to
    `f 10` (else `mfold_labels` contradiction), placing `h` at `g 22` (`ref_b3_t2_h17_*`);
  * `k ∈ {f 11..f 16}`: impossible since two branches (including branch `3`) both force an L3
    neighbour of `h`, contradicting `mfold_labels`.
* `Hyp.no_b3_t3` (`t = 3`, `h, k ∈ L₃(x)`, `horiz₃ + b₄ = 2`):
  `no_t0` forces `mBranchCov lh lk hor = 7`, normalizing via `lookupB3T3_1h` (`1h0f`) or
  `lookupB3T3_2f` (`0h2f`) to the `100` orbits in `CertsB3.refuted_b3_t3`.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub43

open SimpleGraph Finset MergedTree MergedChart TreeChart Defs CertsB3 NormalizeB3

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem or_mod2 (a b : ℕ) : (a ||| b) % 2 = 1 ↔ a % 2 = 1 ∨ b % 2 = 1 := by
  have h0 : ∀ n : ℕ, n % 2 = 1 ↔ n.testBit 0 = true := fun n => by
    rw [Nat.testBit_zero]; simp
  rw [h0, h0, h0, Nat.testBit_or, Bool.or_eq_true]

private def mCBase (lh : ℕ) : ℕ :=
  match lh with | 17 => 0 | 18 => 16 | 19 => 8 | _ => 40

private theorem mCBase_ok : ∀ lh ∈ [17, 18, 19, 20], mAut (mCBase lh) 17 = lh := by decide +kernel

private theorem orbitsB3T3_spec : ∀ s ∈ orbitsB3T3,
    10 ≤ s.1 ∧ s.1 < 21 ∧ 10 ≤ s.2.1 ∧ s.2.1 < 21 ∧ s.1 ≠ s.2.1 ∧
    s.2.2.1.Nodup ∧ (∀ e ∈ s.2.2.1, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 21) ∧
    s.2.2.2.Nodup ∧ (∀ e ∈ s.2.2.2, 11 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 21) ∧
    21 + s.2.2.2.length + (MergedChart.freshSlots [(s.1, 1), (s.2.1, 2)] s.2.2.1 s.2.2.2).length = 43 := by
  decide +kernel

private theorem sublist_idx_two {α : Type*} [DecidableEq α] {xs : List α} (hnd : xs.Nodup)
    {a b : α} (hsub : [a, b].Sublist xs) :
    xs.idxOf a < xs.idxOf b ∧ xs.idxOf b < xs.length := by
  have hb : b ∈ xs := hsub.subset (by simp)
  refine ⟨?_, List.idxOf_lt_length_of_mem hb⟩
  induction xs with
  | nil => cases hsub
  | cons z zs ih =>
    have ⟨hz, hnd'⟩ := List.nodup_cons.mp hnd
    cases hsub with
    | cons _ h =>
      have ha : a ∈ zs := h.subset (by simp)
      have hb' : b ∈ zs := h.subset (by simp)
      have haz : z ≠ a := fun e => hz (e ▸ ha)
      have hbz : z ≠ b := fun e => hz (e ▸ hb')
      simp only [List.idxOf_cons_ne _ haz, List.idxOf_cons_ne _ hbz]
      exact Nat.succ_lt_succ (ih hnd' h hb')
    | cons_cons _ h =>
      have hb' : b ∈ zs := h.subset (by simp)
      have hab : a ≠ b := fun e => hz (e ▸ hb')
      simp only [List.idxOf_cons_self, List.idxOf_cons_ne _ hab]
      exact Nat.zero_lt_succ _

/-- In `IsMTree G x f`, if `G.dist x v = 1` (`v = f b`) and `u = f lu` (`10 ≤ lu < 21`) is NOT in
branch `b` (bit `b - 1` of `mLabelMask lu` is `0`), then `3 ≤ G.dist (f lu) (f b)`. -/
private theorem mtree_dist_ge_three_of_mask_zero {x : V} {f : ℕ → V} (hc : G.Connected)
    (hM : IsMTree G x f) (h1 : horiz G x 1 = 0)
    {b lu : ℕ} (hb : 0 < b) (hb' : b < 4) (hlu : 10 ≤ lu) (hlu' : lu < 21)
    (hzero : (mLabelMask lu >>> (b - 1)) % 2 = 0) : 3 ≤ G.dist (f lu) (f b) := by
  have db : G.dist x (f b) = 1 := by rw [hM.dist b (by omega)]; exact lay_one b (by omega) hb hb'
  have dlu : G.dist x (f lu) = 3 := hM.dist_three hlu hlu'
  rw [SimpleGraph.dist_comm]
  by_contra hlt
  have hge2 : 2 ≤ G.dist (f b) (f lu) := by
    have := dist_le_dist_add hc x (f b) (f lu); omega
  have hd2 : G.dist (f b) (f lu) = 2 := by omega
  obtain ⟨p, hplu, hbp⟩ := exists_parent hc (f b) (by omega : 0 < G.dist (f b) (f lu))
  have hbp' : G.Adj (f b) p := SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
  have dxp : G.dist x p = 2 := by
    have t1 := dist_adj_le hc x hbp'
    have t2 := dist_adj_le hc x hplu.symm
    have hp1 : G.dist x p ≠ 1 := fun e => not_adj_of_horiz_eq_zero h1 db e hbp'
    omega
  obtain ⟨lp, hlp1, hlp2, rfl⟩ := hM.cover₂ hc dxp
  obtain ⟨j1, hj1, hm1, heq1⟩ := hM.nbr b (by omega) (f lp) hbp'
  have ej1 : j1 = lp := hM.inj j1 hj1 lp (by omega) heq1.symm
  rw [ej1] at hm1
  obtain ⟨j2, hj2, hm2, heq2⟩ := hM.nbr lp hlp2 (f lu) hplu
  have ej2 : j2 = lu := hM.inj j2 hj2 lu hlu' heq2.symm
  rw [ej2] at hm2
  have hfin : ∀ br ∈ [1, 2, 3], ∀ u ∈ mparents,
      (mLabelMask u >>> (br - 1)) % 2 = 0 →
      ∀ p ∈ List.range 10, 4 ≤ p →
        ¬(((br, p) ∈ mtree ∨ (p, br) ∈ mtree) ∧ ((p, u) ∈ mtree ∨ (u, p) ∈ mtree)) := by
    decide +kernel
  exact hfin b (by simp; omega) lu (mem_mparents_iff.mpr ⟨hlu, hlu'⟩) hzero
    lp (List.mem_range.mpr hlp2) hlp1 ⟨hm1, hm2⟩

/-- In `IsMTree G x f`, if `G.dist (f b) w = 3` for a rim vertex `w` (`G.dist x w = 4`), then `w`
is adjacent to some `f l` (`10 ≤ l < 21`) with bit `b - 1` of `mLabelMask l` equal to `1`. -/
private theorem mtree_rim_parent_in_branch {x : V} {f : ℕ → V} (hc : G.Connected)
    (hM : IsMTree G x f) {b : ℕ} (hb : 0 < b) (hb' : b < 4) {w : V} (dw : G.dist x w = 4)
    (d3 : G.dist (f b) w = 3) :
    ∃ l, 10 ≤ l ∧ l < 21 ∧ (mLabelMask l >>> (b - 1)) % 2 = 1 ∧ G.Adj (f l) w := by
  have db : G.dist x (f b) = 1 := by rw [hM.dist b (by omega)]; exact lay_one b (by omega) hb hb'
  obtain ⟨p, q, hbp, hpq, hqw, dp, dq⟩ := TreeChart.dist_three_step_layer4 hc db dw d3
  obtain ⟨lp, hlp1, hlp2, rfl⟩ := hM.cover₂ hc dp
  obtain ⟨lq, hlq1, hlq2, rfl⟩ := hM.cover₃ hc dq
  obtain ⟨j1, hj1, hm1, heq1⟩ := hM.nbr b (by omega) (f lp) hbp
  have ej1 : j1 = lp := hM.inj j1 hj1 lp (by omega) heq1.symm
  rw [ej1] at hm1
  obtain ⟨j2, hj2, hm2, heq2⟩ := hM.nbr lp hlp2 (f lq) hpq
  have ej2 : j2 = lq := hM.inj j2 hj2 lq hlq2 heq2.symm
  rw [ej2] at hm2
  have hfin : ∀ br ∈ [1, 2, 3], ∀ p ∈ List.range 10, 4 ≤ p → ∀ u ∈ mparents,
      ((br, p) ∈ mtree ∨ (p, br) ∈ mtree) → ((p, u) ∈ mtree ∨ (u, p) ∈ mtree) →
      (mLabelMask u >>> (br - 1)) % 2 = 1 := by decide +kernel
  exact ⟨lq, hlq1, hlq2, hfin b (by simp; omega) lp (List.mem_range.mpr hlp2) hlp1
    lq (mem_mparents_iff.mpr ⟨hlq1, hlq2⟩) hm1 hm2, hqw⟩

/-- In `IsMTree G x f` with `horiz₁ = horiz₂ = 0`, if `G.dist (f b) (f lu) = 3` for a layer-three
vertex `f lu`, then some layer-three vertex `f l` in branch `b` (bit `b - 1` of `mLabelMask l` is
`1`) is adjacent to `f lu`. -/
private theorem mtree_horiz_of_dist_three {x : V} {f : ℕ → V} (hc : G.Connected)
    (hM : IsMTree G x f) (h1 : horiz G x 1 = 0) (h2 : horiz G x 2 = 0)
    {b lu : ℕ} (hb : 0 < b) (hb' : b < 4) (hlu : 10 ≤ lu) (hlu' : lu < 21)
    (d3 : G.dist (f b) (f lu) = 3) :
    ∃ l, 10 ≤ l ∧ l < 21 ∧ (mLabelMask l >>> (b - 1)) % 2 = 1 ∧ G.Adj (f l) (f lu) := by
  have db : G.dist x (f b) = 1 := by rw [hM.dist b (by omega)]; exact lay_one b (by omega) hb hb'
  have dlu : G.dist x (f lu) = 3 := hM.dist_three hlu hlu'
  obtain ⟨p, q, hbp, hpq, hqu, dp, dq⟩ := TreeChart.dist_three_step_layer3 hc h1 db dlu d3
  have dq3 : G.dist x q = 3 := dq.resolve_left fun dq2 => not_adj_of_horiz_eq_zero h2 dp dq2 hpq
  obtain ⟨lp, hlp1, hlp2, rfl⟩ := hM.cover₂ hc dp
  obtain ⟨lq, hlq1, hlq2, rfl⟩ := hM.cover₃ hc dq3
  obtain ⟨j1, hj1, hm1, heq1⟩ := hM.nbr b (by omega) (f lp) hbp
  have ej1 : j1 = lp := hM.inj j1 hj1 lp (by omega) heq1.symm
  rw [ej1] at hm1
  obtain ⟨j2, hj2, hm2, heq2⟩ := hM.nbr lp hlp2 (f lq) hpq
  have ej2 : j2 = lq := hM.inj j2 hj2 lq hlq2 heq2.symm
  rw [ej2] at hm2
  have hfin : ∀ br ∈ [1, 2, 3], ∀ p ∈ List.range 10, 4 ≤ p → ∀ u ∈ mparents,
      ((br, p) ∈ mtree ∨ (p, br) ∈ mtree) → ((p, u) ∈ mtree ∨ (u, p) ∈ mtree) →
      (mLabelMask u >>> (br - 1)) % 2 = 1 := by decide +kernel
  exact ⟨lq, hlq1, hlq2, hfin b (by simp; omega) lp (List.mem_range.mpr hlp2) hlp1
    lq (mem_mparents_iff.mpr ⟨hlq1, hlq2⟩) hm1 hm2, hqu⟩

variable {h k : V}

namespace Hyp

variable (H : Hyp G h k)
include H

/-- **Step 3a (`b₃ = 1, t = 2`).** Assuming `no_t0` and `no_a2`, no W-root has `b₃ = 1` and `t = 2`. -/
theorem no_b3_t2
    (no_t0 : ∀ w : V, 3 ≤ G.dist h w → 3 ≤ G.dist k w →
      1 ≤ ∑ u ∈ layer G w 3, (G.degree u - 3))
    (no_a2 : ∀ w : V, 3 ≤ G.dist h w → 3 ≤ G.dist k w → horiz G w 2 = 0)
    {x : V} (hx : 3 ≤ G.dist h x) (hx' : 3 ≤ G.dist k x)
    (hb3 : surplus G x 3 = 1) (ht2 : ∑ u ∈ layer G x 3, (G.degree u - 3) = 2) : False := by
  have hc := H.conn
  have hid := H.identity hx hx'
  have ha2 := no_a2 x hx hx'
  have h1 : horiz G x 1 = 0 := by omega
  have b2 : surplus G x 2 = 0 := by omega
  obtain ⟨kh, hkh⟩ := even_horiz (G := G) x 3
  have h3 : horiz G x 3 = 0 := by omega
  have b4 : surplus G x 4 = 1 := by omega
  rw [H.excess_eq x] at ht2
  have dxk : G.dist x k = 3 := by
    by_contra h'; by_cases hh : G.dist x h = 3 <;> simp [hh, h'] at ht2
  have dxh : G.dist x h = 4 := by
    have le4 := H.diam.2 x h
    have ne3 : G.dist x h ≠ 3 := by intro e; simp [e, dxk] at ht2
    rw [SimpleGraph.dist_comm] at hx; omega
  have cub2 : ∀ {v}, G.dist x v ≤ 2 → G.degree v = 3 := fun {v} dv =>
    H.cubic v (fun e => by subst e; omega) (fun e => by subst e; omega)
  obtain ⟨f₀, hM₀⟩ := MergedTree.exists_mtree hc cub2 h1 ha2 b2 H.no4 hb3
  obtain ⟨lk, hlk1, hlk2, hfk⟩ := hM₀.cover₃ hc dxk
  obtain ⟨rlist₀, hr_sub, hr_nd, hr_len, hr_v, -⟩ := fold_extract_mtree hc hM₀ H.no4 H.no8
  have hr1 : rlist₀.length = 1 := by omega
  -- Helper: any branch `b ∈ {1, 2, 3}` not containing `lk` forces `h` to have an L3 neighbour in branch `b`!
  have h_in_branch : ∀ b, 0 < b → b < 4 → (mLabelMask lk >>> (b - 1)) % 2 = 0 →
      ∃ l, 10 ≤ l ∧ l < 21 ∧ (mLabelMask l >>> (b - 1)) % 2 = 1 ∧ G.Adj (f₀ l) h := by
    intro b hb hb' hzero
    have db : G.dist x (f₀ b) = 1 := by rw [hM₀.dist b (by omega)]; exact lay_one b (by omega) hb hb'
    have wbh : 3 ≤ G.dist h (f₀ b) := by
      have t := dist_le_dist_add hc x (f₀ b) h
      rw [db] at t; rw [SimpleGraph.dist_comm (u := h)]; omega
    have wbk : 3 ≤ G.dist k (f₀ b) := hfk ▸ mtree_dist_ge_three_of_mask_zero hc hM₀ h1 hb hb' hlk1 hlk2 hzero
    have ht_pos := no_t0 (f₀ b) wbh wbk
    rw [H.excess_eq] at ht_pos
    have hnk3 : G.dist (f₀ b) k ≠ 3 := fun d3 => by
      obtain ⟨l, hl1, hl2, -, hadj⟩ := mtree_horiz_of_dist_three hc hM₀ h1 ha2 hb hb' hlk1 hlk2 (hfk.symm ▸ d3)
      exact not_adj_of_horiz_eq_zero h3 (hM₀.dist_three hl1 hl2) (hM₀.dist_three hlk1 hlk2) hadj
    have hdh3 : G.dist (f₀ b) h = 3 := by
      by_contra hh; simp [hh, hnk3] at ht_pos
    exact mtree_rim_parent_in_branch hc hM₀ hb hb' dxh hdh3
  match hrl : rlist₀, hr1 with
  | [t₀], _ =>
    have hv0 := hr_v t₀ (by simp)
    by_cases hlk10 : lk = 10
    · -- **Subcase 3a-1: `k = f₀ 10`.** Branch 3 forces `h` into `mBranchCRim`.
      obtain ⟨lc, hlc1, hlc2, hlc_m, hlc_adj⟩ := h_in_branch 3 (by decide) (by decide) (by rw [hlk10]; decide)
      have hlc17 : 17 ≤ lc := by
        have : ∀ l ∈ mparents, (mLabelMask l >>> 2) % 2 = 1 → 17 ≤ l := by decide
        exact this lc (mem_mparents_iff.mpr ⟨hlc1, hlc2⟩) hlc_m
      have hok := lookupB3T2_h10_ok t₀.2 hv0.2.1
      set r := lookupB3T2_h10 t₀.2.1 t₀.2.2
      obtain ⟨hrep, hmap_e⟩ := hok
      have hσ := isMAut_mAut r.1
      have hM₁ := SingleHubHex41.isMTree_comp hM₀ hσ
      have hfk₁ : (f₀ ∘ mAut r.1) 10 = k := by
        change f₀ (mAut r.1 10) = k; rw [mAut_fix10, ← hlk10, hfk]
      have hmap_f : mapsEdgeSet (mAut r.1) [r.2] [t₀.2] = true := by simp [mapsEdgeSet, hmap_e]
      have hrep_v : 11 ≤ r.2.1 ∧ r.2.1 < r.2.2 ∧ r.2.2 < 21 := by
        rcases hrep with heq | heq <;> rw [heq] <;> decide
      obtain ⟨rlist₁, hsnd₁, hnd₁, hv₁⟩ := mfold_transfer hM₀ hσ
        (fun e he => by simp at he; subst he; exact hrep_v) hr_nd
        (fun t ht => let hv := hr_v t ht; ⟨hv.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2⟩)
        hmap_f (List.nodup_singleton _)
      -- Pull `lc ∈ 17..20` back through `mAut r.1` (which preserves `{17, 18, 19, 20}` as a set).
      obtain ⟨lc', hlc'1, hlc'eq⟩ : ∃ lc' ∈ [17, 18, 19, 20], mAut r.1 lc' = lc := by
        have hsurj := hσ.2.2.2.2.2.1 lc (List.mem_range.mpr hlc2)
        obtain ⟨lc', hlc'_r, hlc'_eq⟩ := hsurj
        have hlc'_17 : lc' ∈ [17, 18, 19, 20] := by
          have hfin : ∀ c ∈ List.range 64, ∀ u ∈ List.range 21, 17 ≤ mAut c u → u ∈ [17, 18, 19, 20] := by
            decide +kernel
          have hmod : ∀ u, mAut r.1 u = mAut (r.1 % 64) u := by
            intro u
            have hbit : ∀ k < 6, (r.1 >>> k) % 2 = ((r.1 % 64) >>> k) % 2 := fun k hk => by
              rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
              interval_cases k <;> omega
            unfold mAut TreeChart.optAut
            simp only [Function.comp_apply, hbit 0 (by decide), hbit 1 (by decide), hbit 2 (by decide),
              hbit 3 (by decide), hbit 4 (by decide), hbit 5 (by decide)]
          exact hfin (r.1 % 64) (List.mem_range.mpr (Nat.mod_lt _ (by decide))) lc' hlc'_r
            (by rw [← hmod, hlc'_eq]; exact hlc17)
        exact ⟨lc', hlc'_17, hlc'_eq⟩
      have hdeg₁ : ∀ l, 10 ≤ l → l < 21 → G.degree ((f₀ ∘ mAut r.1) l) = 3 + excessOf [(10, 2)] l := by
        intro l hl1 hl2
        by_cases h10 : l = 10
        · subst h10; rw [hfk₁, H.dk]; decide
        · have hne_k : (f₀ ∘ mAut r.1) l ≠ k := fun e => h10 (hM₁.inj l hl2 10 (by decide) (e.trans hfk₁.symm))
          have hne_h : (f₀ ∘ mAut r.1) l ≠ h := fun e => by have := hM₁.dist_three hl1 hl2; rw [e] at this; omega
          rw [H.cubic _ hne_h hne_k]; simp [excessOf, Ne.symm h10]
      have hno_hor : ∀ a b, 10 ≤ a → a < b → b < 21 →
          G.Adj ((f₀ ∘ mAut r.1) a) ((f₀ ∘ mAut r.1) b) → (a, b) ∈ ([] : List (ℕ × ℕ)) := fun a b ha hab hb hadj =>
        absurd hadj (not_adj_of_horiz_eq_zero h3 (hM₁.dist_three ha (by omega)) (hM₁.dist_three (by omega) hb))
      have hn43 : 21 + rlist₁.length + (MergedChart.freshSlots [(10, 2)] [] (rlist₁.map Prod.snd)).length = 43 := by
        rw [show rlist₁.length = 1 by rw [← List.length_map Prod.snd, hsnd₁]; rfl, hsnd₁]
        rcases hrep with heq | heq <;> rw [heq] <;> decide
      obtain ⟨g, hgtree, hErange, hE, hCl, hfar, hsurj, -⟩ := MergedChart.exists_labels hc hM₁
        (n := 43) (near := [(10, 2)]) (hor := []) (rlist := rlist₁)
        hdeg₁ List.nodup_nil (fun _ hm => by cases hm) (fun _ hm => by cases hm) hno_hor
        hnd₁ hv₁ (fun r' dr' => nbrAt_le_two_of_mtree hc hM₁ H.no4 H.no8 dr') hn43
      rw [hsnd₁] at hErange hE hCl
      have hgk : g 10 = k := (hgtree 10 (by decide)).trans hfk₁
      -- Locate `h = g p` via `hCl` on `lc' ∈ [17, 18, 19, 20]`:
      have hlc'_lt : lc' < 21 := by simp at hlc'1; omega
      have hlc'_adj : G.Adj (g lc') h := by
        rw [hgtree lc' hlc'_lt]; change G.Adj (f₀ (mAut r.1 lc')) h; rw [hlc'eq]; exact hlc_adj
      obtain ⟨ph, hph_e, hph_eq⟩ := hCl lc' (List.mem_range.mpr hlc'_lt) h hlc'_adj
      have hph_ge21 : 21 ≤ ph := by
        by_contra hlt
        have hlt21 : ph < 21 := by omega
        have hd := hM₁.dist ph hlt21
        have hl := MergedTree.mlayer_le_three ph hlt21
        rw [← hgtree ph hlt21, ← hph_eq] at hd; omega
      have hph_lt43 : ph < 43 := by
        rcases hph_e with hm | hm
        · exact (hErange _ hm).2
        · exact (hErange _ hm).1
      have hph_fwd : (lc', ph) ∈ MergedChart.E [(10, 2)] [] [r.2] := by
        rcases hph_e with hm | hm
        · exact hm
        · exfalso
          have hlt_fst : ∀ e ∈ MergedChart.E [(10, 2)] [] [r.2], e.1 < 21 := by
            rcases hrep with heq | heq <;> rw [heq] <;> decide +kernel
          have := hlt_fst (ph, lc') hm; omega
      have hph_mem : ph ∈ mBranchCRim 43 [(10, 2)] [] [r.2] := by
        unfold mBranchCRim
        rw [List.mem_filter]
        refine ⟨List.mem_map.mpr ⟨ph - 21, List.mem_range.mpr (by omega), by omega⟩, ?_⟩
        rw [List.any_eq_true]
        exact ⟨lc', hlc'1, by simpa [List.contains_eq_mem] using hph_fwd⟩
      rcases hrep with heq | heq
      · rw [heq] at hErange hE hCl hph_mem
        exact H.false_of_chart_labels_init0_swap g hErange hE hCl hfar hph_lt43 (by decide)
          hph_eq.symm hgk (ref_b3_t2_h10_11_12 ph hph_mem)
      · rw [heq] at hErange hE hCl hph_mem
        exact H.false_of_chart_labels_init0_swap g hErange hE hCl hfar hph_lt43 (by decide)
          hph_eq.symm hgk (ref_b3_t2_h10_17_19 ph hph_mem)
    · by_cases hlk17 : 17 ≤ lk
      · -- **Subcase 3a-2: `17 ≤ lk < 21`.** Branches 1 and 2 both force an L3 neighbour of `h`;
        -- by `mfold_labels`, both must equal `10` (`G.Adj (f₀ 10) h`), placing `h` at `g 22`!
        obtain ⟨l1, hl1a, hl1b, hm1, ha1⟩ := h_in_branch 1 (by decide) (by decide) (by
          have : ∀ u ∈ [17, 18, 19, 20], (mLabelMask u >>> 0) % 2 = 0 := by decide
          exact this lk (by simp; omega))
        obtain ⟨l2, hl2a, hl2b, hm2, ha2'⟩ := h_in_branch 2 (by decide) (by decide) (by
          have : ∀ u ∈ [17, 18, 19, 20], (mLabelMask u >>> 1) % 2 = 0 := by decide
          exact this lk (by simp; omega))
        have h10h : G.Adj (f₀ 10) h := by
          by_cases e1 : l1 = 10
          · rwa [← e1]
          · by_cases e2 : l2 = 10
            · rwa [← e2]
            · exfalso
              have hne : l1 ≠ l2 := by
                have : ∀ a ∈ mparents, ∀ b ∈ mparents, a ≠ 10 → b ≠ 10 →
                    (mLabelMask a >>> 0) % 2 = 1 → (mLabelMask b >>> 1) % 2 = 1 →
                    a ≠ b ∧ manc a ≠ manc b := by decide +kernel
                exact (this l1 (mem_mparents_iff.mpr ⟨hl1a, hl1b⟩) l2 (mem_mparents_iff.mpr ⟨hl2a, hl2b⟩) e1 e2 hm1 hm2).1
              have hanc_ne : manc l1 ≠ manc l2 := by
                have : ∀ a ∈ mparents, ∀ b ∈ mparents, a ≠ 10 → b ≠ 10 →
                    (mLabelMask a >>> 0) % 2 = 1 → (mLabelMask b >>> 1) % 2 = 1 →
                    a ≠ b ∧ manc a ≠ manc b := by decide +kernel
                exact (this l1 (mem_mparents_iff.mpr ⟨hl1a, hl1b⟩) l2 (mem_mparents_iff.mpr ⟨hl2a, hl2b⟩) e1 e2 hm1 hm2).2
              exact hanc_ne (mfold_labels H.no4 H.no8 hM₀ dxh hl1a hl1b hl2a hl2b hne ha1.symm ha2'.symm).2.2.1
        -- Normalize `lk` to `17` via `mCBase lk`, then normalize the fold fixing `17`!
        set c₀ := mCBase lk
        have hσ₀ := isMAut_mAut c₀
        have hM₁ := SingleHubHex41.isMTree_comp hM₀ hσ₀
        have hfk₁ : (f₀ ∘ mAut c₀) 17 = k := by
          change f₀ (mAut c₀ 17) = k; rw [mCBase_ok lk (by simp; omega), hfk]
        have h10h₁ : G.Adj ((f₀ ∘ mAut c₀) 10) h := by
          change G.Adj (f₀ (mAut c₀ 10)) h; rwa [mAut_fix10]
        obtain ⟨rlist₁, hr1_sub, hr1_nd, hr1_len, hr1_v, -⟩ := fold_extract_mtree hc hM₁ H.no4 H.no8
        have hr1_1 : rlist₁.length = 1 := by omega
        match hrl1 : rlist₁, hr1_1 with
        | [t₁], _ =>
          have hv1 := hr1_v t₁ (by simp)
          have hok := lookupB3T2_h17_ok t₁.2 hv1.2.1
          set r := lookupB3T2_h17 t₁.2.1 t₁.2.2
          obtain ⟨hfix17, hrep, hmap_e⟩ := hok
          have hσ₁ := isMAut_mAut r.1
          have hM₂ := SingleHubHex41.isMTree_comp hM₁ hσ₁
          have hfk₂ : ((f₀ ∘ mAut c₀) ∘ mAut r.1) 17 = k := by
            change (f₀ ∘ mAut c₀) (mAut r.1 17) = k; rw [hfix17, hfk₁]
          have h10h₂ : G.Adj (((f₀ ∘ mAut c₀) ∘ mAut r.1) 10) h := by
            change G.Adj ((f₀ ∘ mAut c₀) (mAut r.1 10)) h; rwa [mAut_fix10]
          have hrep_v : 11 ≤ r.2.1 ∧ r.2.1 < r.2.2 ∧ r.2.2 < 21 := by
            rcases hrep with heq | heq | heq <;> rw [heq] <;> decide
          have hmap_f : mapsEdgeSet (mAut r.1) [r.2] [t₁.2] = true := by simp [mapsEdgeSet, hmap_e]
          obtain ⟨rlist₂, hsnd₂, hnd₂, hv₂⟩ := mfold_transfer hM₁ hσ₁
            (fun e he => by simp at he; subst he; exact hrep_v) hr1_nd
            (fun t ht => let hv := hr1_v t ht; ⟨hv.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2⟩)
            hmap_f (List.nodup_singleton _)
          have hdeg₂ : ∀ l, 10 ≤ l → l < 21 → G.degree (((f₀ ∘ mAut c₀) ∘ mAut r.1) l) = 3 + excessOf [(17, 2)] l := by
            intro l hl1 hl2
            by_cases h17 : l = 17
            · subst h17; rw [hfk₂, H.dk]; decide
            · have hne_k : ((f₀ ∘ mAut c₀) ∘ mAut r.1) l ≠ k :=
                fun e => h17 (hM₂.inj l hl2 17 (by decide) (e.trans hfk₂.symm))
              have hne_h : ((f₀ ∘ mAut c₀) ∘ mAut r.1) l ≠ h :=
                fun e => by have := hM₂.dist_three hl1 hl2; rw [e] at this; omega
              rw [H.cubic _ hne_h hne_k]; simp [excessOf, Ne.symm h17]
          have hno_hor : ∀ a b, 10 ≤ a → a < b → b < 21 →
              G.Adj (((f₀ ∘ mAut c₀) ∘ mAut r.1) a) (((f₀ ∘ mAut c₀) ∘ mAut r.1) b) →
              (a, b) ∈ ([] : List (ℕ × ℕ)) := fun a b ha hab hb hadj =>
            absurd hadj (not_adj_of_horiz_eq_zero h3 (hM₂.dist_three ha (by omega)) (hM₂.dist_three (by omega) hb))
          have hn43 : 21 + rlist₂.length + (MergedChart.freshSlots [(17, 2)] [] (rlist₂.map Prod.snd)).length = 43 := by
            rw [show rlist₂.length = 1 by rw [← List.length_map Prod.snd, hsnd₂]; rfl, hsnd₂]
            rcases hrep with heq | heq | heq <;> rw [heq] <;> decide
          obtain ⟨g, hgtree, hErange, hE, hCl, hfar, -, hg10⟩ := MergedChart.exists_labels hc hM₂
            (n := 43) (near := [(17, 2)]) (hor := []) (rlist := rlist₂)
            hdeg₂ List.nodup_nil (fun _ hm => by cases hm) (fun _ hm => by cases hm) hno_hor
            hnd₂ hv₂ (fun r' dr' => nbrAt_le_two_of_mtree hc hM₂ H.no4 H.no8 dr') hn43
          rw [hsnd₂] at hErange hE hCl hg10
          have hgk : g 17 = k := (hgtree 17 (by decide)).trans hfk₂
          have hcap10 : MergedChart.freshCap [(17, 2)] [] [r.2] 10 = 1 := by
            rcases hrep with heq | heq | heq <;> rw [heq] <;> decide
          have hgh : g 22 = h := hg10 h dxh h10h₂ hcap10
          rcases hrep with heq | heq | heq
          · rw [heq] at hErange hE hCl
            exact H.false_of_chart_labels_init0 g hErange hE hCl hfar (by decide) (by decide) hgh hgk
              ref_b3_t2_h17_11_12
          · rw [heq] at hErange hE hCl
            exact H.false_of_chart_labels_init0 g hErange hE hCl hfar (by decide) (by decide) hgh hgk
              ref_b3_t2_h17_17_19
          · rw [heq] at hErange hE hCl
            exact H.false_of_chart_labels_init0 g hErange hE hCl hfar (by decide) (by decide) hgh hgk
              ref_b3_t2_h17_18_19
      · -- **Subcase 3a-3: `11 ≤ lk < 17`.** Impossible analytically (two disjoint branches including
        -- branch 3 both force an L3 neighbour of `h`, contradicting `mfold_labels`!).
        obtain ⟨lc, hlc1, hlc2, hmc, hac⟩ := h_in_branch 3 (by decide) (by decide) (by
          have : ∀ u ∈ mparents, 11 ≤ u → u < 17 → (mLabelMask u >>> 2) % 2 = 0 := by decide
          exact this lk (mem_mparents_iff.mpr ⟨hlk1, hlk2⟩) (by omega) (by omega))
        let bo : ℕ := if lk < 14 then 2 else 1
        have hbo_z : (mLabelMask lk >>> (bo - 1)) % 2 = 0 := by
          have : ∀ u ∈ mparents, 11 ≤ u → u < 17 →
              (mLabelMask u >>> ((if u < 14 then 2 else 1) - 1)) % 2 = 0 := by decide
          exact this lk (mem_mparents_iff.mpr ⟨hlk1, hlk2⟩) (by omega) (by omega)
        obtain ⟨lo, hlo1, hlo2, hmo, hao⟩ := h_in_branch bo (by dsimp [bo]; split_ifs <;> decide)
          (by dsimp [bo]; split_ifs <;> decide) hbo_z
        have hne : lo ≠ lc ∧ (lo ≠ 10 → manc lo ≠ manc lc) := by
          have : ∀ br ∈ [1, 2], ∀ a ∈ mparents, ∀ b ∈ mparents,
              (mLabelMask a >>> (br - 1)) % 2 = 1 → (mLabelMask b >>> 2) % 2 = 1 →
              a ≠ b ∧ (a ≠ 10 → manc a ≠ manc b) := by decide +kernel
          exact this bo (by dsimp [bo]; split_ifs <;> decide)
            lo (mem_mparents_iff.mpr ⟨hlo1, hlo2⟩) lc (mem_mparents_iff.mpr ⟨hlc1, hlc2⟩) hmo hmc
        have hml := mfold_labels H.no4 H.no8 hM₀ dxh hlo1 hlo2 hlc1 hlc2 hne.1 hao.symm hac.symm
        exact hne.2 (by omega) hml.2.2.1

/-- **Step 3b (`b₃ = 1, t = 3`).** Assuming `no_t0` and `no_a2`, no W-root has `b₃ = 1` and `t = 3`. -/
theorem no_b3_t3
    (no_t0 : ∀ w : V, 3 ≤ G.dist h w → 3 ≤ G.dist k w →
      1 ≤ ∑ u ∈ layer G w 3, (G.degree u - 3))
    (no_a2 : ∀ w : V, 3 ≤ G.dist h w → 3 ≤ G.dist k w → horiz G w 2 = 0)
    {x : V} (hx : 3 ≤ G.dist h x) (hx' : 3 ≤ G.dist k x)
    (hb3 : surplus G x 3 = 1) (ht3 : ∑ u ∈ layer G x 3, (G.degree u - 3) = 3) : False := by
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
  obtain ⟨f₀, hM₀⟩ := MergedTree.exists_mtree hc cub2 h1 ha2 b2 H.no4 hb3
  obtain ⟨lh, hlh1, hlh2, hfh⟩ := hM₀.cover₃ hc dxh
  obtain ⟨lk, hlk1, hlk2, hfk⟩ := hM₀.cover₃ hc dxk
  have hlhk : lh ≠ lk := fun e => H.ne (by rw [← hfh, ← hfk, e])
  obtain ⟨hor₀, -, hhor_nd, hhor_len, hhor_v, hhor_all⟩ := horiz_extract_mtree hc hM₀
  obtain ⟨rlist₀, hr_sub, hr_nd, hr_len, hr_v, -⟩ := fold_extract_mtree hc hM₀ H.no4 H.no8
  -- Prove `mBranchCov lh lk hor₀ = 7` from `no_t0`!
  have hbit_cov : ∀ b, 0 < b → b < 4 → (mBranchCov lh lk hor₀ >>> (b - 1)) % 2 = 1 := by
    intro b hb hb'
    have hbit_or : ∀ (m e : ℕ), (m >>> (b - 1)) % 2 = 1 → ((m ||| e) >>> (b - 1)) % 2 = 1 := by
      intro m e hm; rw [Nat.shiftRight_or_distrib, or_mod2]; exact Or.inl hm
    have hfold_mono : ∀ (es : List (ℕ × ℕ)) (m : ℕ), (m >>> (b - 1)) % 2 = 1 →
        ((es.foldl (fun acc e =>
          let m1 := if e.1 = lh || e.1 = lk then acc ||| mLabelMask e.2 else acc
          if e.2 = lh || e.2 = lk then m1 ||| mLabelMask e.1 else m1) m) >>> (b - 1)) % 2 = 1 := by
      intro es; induction es with
      | nil => intro m hm; exact hm
      | cons e rest ih =>
        intro m hm
        apply ih
        dsimp only
        split_ifs
        · exact hbit_or _ _ (hbit_or _ _ hm)
        · exact hbit_or _ _ hm
        · exact hbit_or _ _ hm
        · exact hm
    have hfold_hit : ∀ (es : List (ℕ × ℕ)) (m : ℕ) (e : ℕ × ℕ), e ∈ es →
        (((if e.1 = lh || e.1 = lk then mLabelMask e.2 else 0) |||
          (if e.2 = lh || e.2 = lk then mLabelMask e.1 else 0)) >>> (b - 1)) % 2 = 1 →
        ((es.foldl (fun acc d =>
          let m1 := if d.1 = lh || d.1 = lk then acc ||| mLabelMask d.2 else acc
          if d.2 = lh || d.2 = lk then m1 ||| mLabelMask d.1 else m1) m) >>> (b - 1)) % 2 = 1 := by
      intro es; induction es with
      | nil => intro _ _ hm; cases hm
      | cons d rest ih =>
        intro m e he hhit
        rcases List.mem_cons.mp he with rfl | he'
        · rw [List.foldl_cons]
          apply hfold_mono
          dsimp only
          split_ifs at hhit ⊢
          · rw [Nat.shiftRight_or_distrib, or_mod2] at hhit
            rw [Nat.shiftRight_or_distrib, Nat.shiftRight_or_distrib, or_mod2, or_mod2]
            rcases hhit with h' | h'
            · exact Or.inl (Or.inr h')
            · exact Or.inr h'
          · rw [Nat.zero_or] at hhit
            rw [Nat.shiftRight_or_distrib, or_mod2]; exact Or.inr hhit
          · rw [Nat.or_zero] at hhit
            rw [Nat.shiftRight_or_distrib, or_mod2]; exact Or.inr hhit
          · simp at hhit
        · exact ih _ e he' hhit
    by_cases hbase : ((mLabelMask lh ||| mLabelMask lk) >>> (b - 1)) % 2 = 1
    · exact hfold_mono hor₀ _ hbase
    · have hzh : (mLabelMask lh >>> (b - 1)) % 2 = 0 := by
        rw [Nat.shiftRight_or_distrib, or_mod2] at hbase
        have : (mLabelMask lh >>> (b - 1)) % 2 ≠ 1 := fun e => hbase (Or.inl e)
        omega
      have hzk : (mLabelMask lk >>> (b - 1)) % 2 = 0 := by
        rw [Nat.shiftRight_or_distrib, or_mod2] at hbase
        have : (mLabelMask lk >>> (b - 1)) % 2 ≠ 1 := fun e => hbase (Or.inr e)
        omega
      have wbh := hfh ▸ mtree_dist_ge_three_of_mask_zero hc hM₀ h1 hb hb' hlh1 hlh2 hzh
      have wbk := hfk ▸ mtree_dist_ge_three_of_mask_zero hc hM₀ h1 hb hb' hlk1 hlk2 hzk
      have ht_pos := no_t0 (f₀ b) wbh wbk
      rw [H.excess_eq] at ht_pos
      have hor_e : ∃ l z, 10 ≤ l ∧ l < 21 ∧ (mLabelMask l >>> (b - 1)) % 2 = 1 ∧
          (z = lh ∨ z = lk) ∧ G.Adj (f₀ l) (f₀ z) := by
        by_cases hh3 : G.dist (f₀ b) h = 3
        · obtain ⟨l, hl1, hl2, hm, hadj⟩ :=
            mtree_horiz_of_dist_three hc hM₀ h1 ha2 hb hb' hlh1 hlh2 (hfh.symm ▸ hh3)
          exact ⟨l, lh, hl1, hl2, hm, Or.inl rfl, hadj⟩
        · have hk3 : G.dist (f₀ b) k = 3 := by by_contra hk'; simp [hh3, hk'] at ht_pos
          obtain ⟨l, hl1, hl2, hm, hadj⟩ :=
            mtree_horiz_of_dist_three hc hM₀ h1 ha2 hb hb' hlk1 hlk2 (hfk.symm ▸ hk3)
          exact ⟨l, lk, hl1, hl2, hm, Or.inr rfl, hadj⟩
      obtain ⟨l, z, hl1, hl2, hml, hzhk, hadj⟩ := hor_e
      have hz1 : 10 ≤ z := by rcases hzhk with rfl | rfl <;> omega
      have hz2 : z < 21 := by rcases hzhk with rfl | rfl <;> omega
      have hne_lz : l ≠ z := fun e => G.irrefl (e ▸ hadj)
      have hz_or : (z = lh || z = lk) = true := by
        rcases hzhk with rfl | rfl <;> simp
      rcases lt_or_gt_of_ne hne_lz with hlt | hgt
      · refine hfold_hit hor₀ _ (l, z) (hhor_all l z hl1 hlt hz2 hadj) ?_
        dsimp only; rw [hz_or]; simp only [↓reduceIte]
        rw [Nat.shiftRight_or_distrib, or_mod2]; exact Or.inr hml
      · refine hfold_hit hor₀ _ (z, l) (hhor_all z l hz1 hgt hl2 hadj.symm) ?_
        dsimp only; rw [hz_or]; simp only [↓reduceIte]
        rw [Nat.shiftRight_or_distrib, or_mod2]; exact Or.inl hml
  have hcov_le : mBranchCov lh lk hor₀ < 8 := by
    have hml : ∀ u, mLabelMask u < 8 := fun u => by unfold mLabelMask; split_ifs <;> omega
    have hstep : ∀ (es : List (ℕ × ℕ)) (m : ℕ), m < 8 →
        es.foldl (fun acc e =>
          let m1 := if e.1 = lh || e.1 = lk then acc ||| mLabelMask e.2 else acc
          if e.2 = lh || e.2 = lk then m1 ||| mLabelMask e.1 else m1) m < 8 := by
      intro es; induction es with
      | nil => intro m hm; exact hm
      | cons e rest ih =>
        intro m hm; apply ih; dsimp only
        have hor_lt : ∀ x y, x < 8 → y < 8 → (x ||| y) < 8 := fun x y hx hy => by
          have : ∀ a ∈ List.range 8, ∀ b ∈ List.range 8, (a ||| b) < 8 := by decide
          exact this x (List.mem_range.mpr hx) y (List.mem_range.mpr hy)
        split_ifs
        · exact hor_lt _ _ (hor_lt _ _ hm (hml _)) (hml _)
        · exact hor_lt _ _ hm (hml _)
        · exact hor_lt _ _ hm (hml _)
        · exact hm
    exact hstep hor₀ _ (by
      have : ∀ a ∈ List.range 8, ∀ b ∈ List.range 8, (a ||| b) < 8 := by decide
      exact this _ (List.mem_range.mpr (hml lh)) _ (List.mem_range.mpr (hml lk)))
  have hcov7 : mBranchCov lh lk hor₀ = 7 := by
    have b0 := hbit_cov 1 (by decide) (by decide)
    have b1 := hbit_cov 2 (by decide) (by decide)
    have b2' := hbit_cov 3 (by decide) (by decide)
    have : ∀ m ∈ List.range 8, (m >>> 0) % 2 = 1 → (m >>> 1) % 2 = 1 → (m >>> 2) % 2 = 1 → m = 7 := by
      decide
    exact this _ (List.mem_range.mpr hcov_le) b0 b1 b2'
  have hdeg₀ : ∀ l, 10 ≤ l → l < 21 → G.degree (f₀ l) = 3 + excessOf [(lh, 1), (lk, 2)] l := by
    intro l hl1 hl2
    by_cases e1 : l = lh
    · subst e1; rw [hfh, H.dh]; simp [excessOf, Ne.symm hlhk]
    · by_cases e2 : l = lk
      · subst e2; rw [hfk, H.dk]; simp [excessOf, hlhk]
      · have nh : f₀ l ≠ h := fun e => e1 (hM₀.inj l hl2 lh hlh2 (e.trans hfh.symm))
        have nk : f₀ l ≠ k := fun e => e2 (hM₀.inj l hl2 lk hlk2 (e.trans hfk.symm))
        rw [H.cubic _ nh nk]; simp [excessOf, Ne.symm e1, Ne.symm e2]
  have hfeas₀ : mIsFeas [(lh, 1), (lk, 2)] hor₀ (rlist₀.map Prod.snd) = true :=
    mIsFeas_of_mtree hM₀ hdeg₀ hhor_nd hhor_v hr_nd
      (fun t ht => let hv := hr_v t ht; ⟨hv.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2⟩)
  -- Shared dispatcher once `(code, spec)` is looked up!
  have dispatch : ∀ (code : ℕ) (s : B3Spec),
      s ∈ orbitsB3T3 → mAut code s.1 = lh → mAut code s.2.1 = lk →
      mapsEdgeSet (mAut code) s.2.2.1 hor₀ = true →
      mapsEdgeSet (mAut code) s.2.2.2 (rlist₀.map Prod.snd) = true → False := by
    intro code s hs_mem hs_h4 hs_h5 hs_hm hs_fm
    obtain ⟨hs1, hs2, hs3, hs4, hsne, hsh_nd, hsh_v, hsf_nd, hsf_v, hsn⟩ := orbitsB3T3_spec s hs_mem
    have hσ := isMAut_mAut code
    have hM₁ := SingleHubHex41.isMTree_comp hM₀ hσ
    have hfh₁ : (f₀ ∘ mAut code) s.1 = h := by change f₀ (mAut code s.1) = h; rw [hs_h4, hfh]
    have hfk₁ : (f₀ ∘ mAut code) s.2.1 = k := by change f₀ (mAut code s.2.1) = k; rw [hs_h5, hfk]
    obtain ⟨hhor1_adj, hhor1_all⟩ := mhoriz_transfer hM₀ hσ hs_hm hsh_v
      (fun d hd => (hhor_v d hd).2.2.2) hhor_all
    obtain ⟨rlist₁, hsnd₁, hnd₁, hv₁⟩ := mfold_transfer hM₀ hσ hsf_v hr_nd
      (fun t ht => let hv := hr_v t ht; ⟨hv.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2⟩)
      hs_fm hsf_nd
    have hdeg₁ : ∀ l, 10 ≤ l → l < 21 → G.degree ((f₀ ∘ mAut code) l) = 3 + excessOf [(s.1, 1), (s.2.1, 2)] l := by
      intro l hl1 hl2
      by_cases e1 : l = s.1
      · subst e1; rw [hfh₁, H.dh]; simp [excessOf, Ne.symm hsne]
      · by_cases e2 : l = s.2.1
        · subst e2; rw [hfk₁, H.dk]; simp [excessOf, hsne]
        · have nh : (f₀ ∘ mAut code) l ≠ h := fun e => e1 (hM₁.inj l hl2 s.1 hs2 (e.trans hfh₁.symm))
          have nk : (f₀ ∘ mAut code) l ≠ k := fun e => e2 (hM₁.inj l hl2 s.2.1 hs4 (e.trans hfk₁.symm))
          rw [H.cubic _ nh nk]; simp [excessOf, Ne.symm e1, Ne.symm e2]
    obtain ⟨g, hgtree, hErange, hE, hCl, hfar, -, -⟩ := MergedChart.exists_labels hc hM₁
      (n := 43) (near := [(s.1, 1), (s.2.1, 2)]) (hor := s.2.2.1) (rlist := rlist₁)
      hdeg₁ hsh_nd hsh_v hhor1_adj hhor1_all hnd₁ hv₁
      (fun r' dr' => nbrAt_le_two_of_mtree hc hM₁ H.no4 H.no8 dr')
      (by rw [show rlist₁.length = s.2.2.2.length by rw [← List.length_map Prod.snd, hsnd₁], hsnd₁]; exact hsn)
    rw [hsnd₁] at hErange hE hCl
    exact H.false_of_chart_labels_init0 g hErange hE hCl hfar (by omega) (by omega)
      ((hgtree s.1 hs2).trans hfh₁) ((hgtree s.2.1 hs4).trans hfk₁) (refuted_b3_t3 s hs_mem)
  -- `2 * hor₀.length + rlist₀.length = 2`: either `(1, 0)` or `(0, 2)`.
  have hsum2 : 2 * hor₀.length + rlist₀.length = 2 := by omega
  by_cases h1h : hor₀.length = 1
  · have hr0 : rlist₀.length = 0 := by omega
    have hr_nil : rlist₀ = [] := List.eq_nil_of_length_eq_zero hr0
    match hhl : hor₀, h1h with
    | [(a, b)], _ =>
      rw [hr_nil] at hfeas₀
      have he := hhor_v (a, b) (by simp)
      have hok := lookupB3T3_1h_ok lh (mem_mparents_iff.mpr ⟨hlh1, hlh2⟩)
        lk (mem_mparents_iff.mpr ⟨hlk1, hlk2⟩) hlhk
        a (mem_mparents_iff.mpr ⟨he.1, by omega⟩) b (mem_mparents_iff.mpr ⟨by omega, he.2.2.1⟩) he.2.1
        hcov7 (by simpa using hfeas₀)
      set r := lookupB3T3_1h lh lk a b
      exact dispatch r.1 r.2 hok.1 hok.2.1 hok.2.2.1 hok.2.2.2.1
        (by rw [hr_nil, hok.2.2.2.2]; simp [mapsEdgeSet])
  · have hh0 : hor₀.length = 0 := by omega
    have hr2 : rlist₀.length = 2 := by omega
    have hh_nil : hor₀ = [] := List.eq_nil_of_length_eq_zero hh0
    match hrl : rlist₀, hr2 with
    | [t₁, t₂], _ =>
      rw [hh_nil] at hcov7 hfeas₀
      have hv1 := hr_v t₁ (by simp); have hv2 := hr_v t₂ (by simp)
      have hvf_len : validMFolds.length = 8 := by decide
      have hsub2 : [t₁.2, t₂.2].Sublist validMFolds := by simpa using hr_sub
      obtain ⟨hij, hj8⟩ := sublist_idx_two validMFolds_nodup hsub2
      rw [hvf_len] at hj8
      set i := validMFolds.idxOf t₁.2
      set j := validMFolds.idxOf t₂.2
      have hget : ∀ e ∈ validMFolds, validMFolds.getD (validMFolds.idxOf e) (11, 12) = e := fun e he => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_idxOf he]; rfl
      have hgi : validMFolds.getD i (11, 12) = t₁.2 := hget t₁.2 hv1.2.1
      have hgj : validMFolds.getD j (11, 12) = t₂.2 := hget t₂.2 hv2.2.1
      have hok := lookupB3T3_2f_ok lh (mem_mparents_iff.mpr ⟨hlh1, hlh2⟩)
        lk (mem_mparents_iff.mpr ⟨hlk1, hlk2⟩) hlhk hcov7
        i (List.mem_range.mpr (by omega)) j (List.mem_range.mpr hj8) hij
        (by rw [hgi, hgj]; simpa using hfeas₀)
      rw [hgi, hgj] at hok
      set r := lookupB3T3_2f lh lk i j
      exact dispatch r.1 r.2 hok.1 hok.2.1 hok.2.2.1 (by rw [hh_nil, hok.2.2.2.1]; simp [mapsEdgeSet])
        (by simpa using hok.2.2.2.2)

end Hyp

end MathProofs.ErdosGyarfas.DiameterFour.MixedHub43
