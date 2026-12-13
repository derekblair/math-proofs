import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.Basic
import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.CertsT0_M
import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.CertsT0_M22a
import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.CertsT0_M22b
import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.NormalizeT0

/-!
# Mixed hubs at order 41: Step 1 (`t = 0`)

No W-root `x` can lie at distance `4` from both hubs `h` and `k` (`Hyp.no_t0`):
* **`b₃ = 1`** (`a₃ = 0, b₄ = 1`): the unique rim fold normalizes under `mAut` to `(11, 12)`
  (`CertsT0_M.ref_11_12`) or `(17, 19)` (`CertsT0_M.ref_17_19_bulk`, `ref_17_19_21_*`, and
  `CertsT0_M22a`/`CertsT0_M22b`, using the stabilizer of `{(17, 19)}` and sibling rim swaps).
* **`b₃ = 0`** (`2 a₃ + b₄ = 5`):
  * `(0, 5)` is excluded analytically: by `no_disjoint_folds_tree` each branch carries `≤ 2` folds,
    so two branches carry `2` folds each and both see `h` at distance `3` (`two_folds_force_t3_t0`),
    contradicting `no_both_see_rim_tree`.
  * `(1, 3)` splits into `1+1+1` (`refuted_1h3f_111`) and `2+1+0` (`refuted_1h3f_210`, with both
    hubs forced into branch `3` rim by `two_folds_force_t3_t0`).
  * `(2, 1)` normalizes the fold to `(18, 20)` and the two edges outside branch `3` via
    `lookupT0_2h1f` (`refuted_2h1f`).
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub41

open SimpleGraph Finset RootedTree TreeChart MergedTree MergedChart
open MixedHub43.Defs MixedHub41.Defs CertsT0_M CertsT0_M22a CertsT0_M22b CertsT0_T NormalizeT0

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Auxiliary finite checks for `CaseT0` -/

/-- Stabilizer normalizer in `mAut` fixing `{(17, 19)}` and mapping any `l ∈ 11..20` to `{11, 12, 17, 18}`. -/
private def stab1719Norm (l : ℕ) : ℕ × ℕ :=
  match l with
  | 11 => (0, 11)
  | 14 => (1, 11)
  | 12 => (0, 12)
  | 13 => (2, 12)
  | 15 => (1, 12)
  | 16 => (5, 12)
  | 17 => (0, 17)
  | 19 => (8, 17)
  | 18 => (0, 18)
  | 20 => (8, 18)
  | _  => (0, 11)

private theorem stab1719Norm_ok : ∀ l ∈ [11, 12, 13, 14, 15, 16, 17, 18, 19, 20],
    let r := stab1719Norm l
    r.2 ∈ [11, 12, 17, 18] ∧
    normEdge (mAut r.1) (17, 19) = (17, 19) ∧
    mAut r.1 r.2 = l := by decide +kernel

private theorem swap_sym_23_24 : ∀ e ∈ MergedChart.E [] [] [(17, 19)],
    ((if e.1 = 23 then 24 else if e.1 = 24 then 23 else e.1),
     (if e.2 = 23 then 24 else if e.2 = 24 then 23 else e.2)) ∈ MergedChart.E [] [] [(17, 19)] := by
  decide +kernel

private theorem swap_sym_25_26 : ∀ e ∈ MergedChart.E [] [] [(17, 19)],
    ((if e.1 = 25 then 26 else if e.1 = 26 then 25 else e.1),
     (if e.2 = 25 then 26 else if e.2 = 26 then 25 else e.2)) ∈ MergedChart.E [] [] [(17, 19)] := by
  decide +kernel

private theorem swap_sym_36_37 : ∀ e ∈ MergedChart.E [] [] [(17, 19)],
    ((if e.1 = 36 then 37 else if e.1 = 37 then 36 else e.1),
     (if e.2 = 36 then 37 else if e.2 = 37 then 36 else e.2)) ∈ MergedChart.E [] [] [(17, 19)] := by
  decide +kernel

private theorem rim_children_1719 : ∀ l ∈ [11, 12, 17, 18], ∀ q ∈ List.range 41,
    21 ≤ q → q ≠ 21 → ((l, q) ∈ MergedChart.E [] [] [(17, 19)] ∨ (q, l) ∈ MergedChart.E [] [] [(17, 19)]) →
    q ∈ [23, 24, 25, 26, 35, 36, 37] := by decide +kernel

private def normFoldCode (u v : ℕ) : ℕ :=
  let b := (u - 10) / 4
  let p := match b with | 0 => 3 | 1 => 2 | _ => 0
  let bits := (((u - 10) % 2) <<< 7) ||| (((v - 10) % 2) <<< 8)
  512 * p + bits

private theorem normFoldCode_ok : ∀ e ∈ validFolds,
    normEdge (fullAut (normFoldCode e.1 e.2)) (18, 20) = e := by decide +kernel

private theorem allHorNoC_nodup : allHorNoC.Nodup := by decide +kernel
private theorem allHorNoC_len : allHorNoC.length = 60 := by decide +kernel

private theorem orbits111_spec : ∀ e ∈ orbits1h3f_111,
    10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 ∧
    22 + 3 + (TreeChart.freshSlots [] [e] [(10, 12), (14, 16), (18, 20)]).length = 41 := by decide +kernel

private theorem orbits210_spec : ∀ e ∈ orbits1h3f_210,
    10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 ∧
    22 + 3 + (TreeChart.freshSlots [] [e] [(10, 12), (18, 20), (18, 21)]).length = 41 := by decide +kernel

private theorem orbits2h1f_spec : ∀ hor ∈ orbits2h1f,
    hor.Nodup ∧ (∀ e ∈ hor, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22) ∧
    22 + 1 + (TreeChart.freshSlots [] hor [(18, 20)]).length = 41 := by decide +kernel

private theorem sublist_idx_lt {α : Type*} [DecidableEq α] {xs : List α} (hnd : xs.Nodup)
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

private theorem foldCountTree_sum {fs : List (ℕ × ℕ)} (hsub : fs.Sublist validFolds) :
    foldCountTree fs 1 + foldCountTree fs 2 + foldCountTree fs 3 = fs.length := by
  have hall : ∀ e ∈ fs, anc e.1 = 1 ∨ anc e.1 = 2 ∨ anc e.1 = 3 := fun e he => by
    have hv := MixedHub43.validFolds_spec (hsub.subset he)
    have ha := anc_of_three e.1 (by omega) hv.1; omega
  clear hsub
  induction fs with
  | nil => rfl
  | cons e rest ih =>
    have he := hall e List.mem_cons_self
    have ih' := ih (fun e' he' => hall e' (List.mem_cons_of_mem e he'))
    unfold foldCountTree at ih' ⊢
    simp only [List.filter_cons, List.length_cons]
    rcases he with h | h | h <;> simp [h] <;> omega

variable {h k : V}

namespace Hyp

variable (H : Hyp G h k)
include H

/-- **Step 1 (`t = 0`).** Every W-root `x` sees at least one hub at distance `3`. -/
theorem no_t0 {x : V} (hx : H.IsW x) : 1 ≤ ∑ u ∈ layer G x 3, (G.degree u - 3) := by
  by_contra hlt
  have ht0 : ∑ u ∈ layer G x 3, (G.degree u - 3) = 0 := by omega
  have hc := H.conn
  have hid := H.identity hx.1 hx.2
  rw [ht0, add_zero] at hid
  obtain ⟨m2, hm2⟩ := even_horiz (G := G) x 2
  have h1 : horiz G x 1 = 0 := by omega
  have h2 : horiz G x 2 = 0 := by omega
  have b2 : surplus G x 2 = 0 := by omega
  rw [H.excess_eq x] at ht0
  have hxh : G.dist x h = 4 := by
    have le4 := H.diam.2 x h; have ne3 : G.dist x h ≠ 3 := by intro e; simp [e] at ht0
    have := hx.1; rw [SimpleGraph.dist_comm] at this; omega
  have hxk : G.dist x k = 4 := by
    have le4 := H.diam.2 x k; have ne3 : G.dist x k ≠ 3 := by intro e; simp [e] at ht0
    have := hx.2; rw [SimpleGraph.dist_comm] at this; omega
  have cub3 : ∀ {v}, G.dist x v ≤ 3 → G.degree v = 3 := fun {v} dv =>
    H.cubic v (fun e => by subst e; omega) (fun e => by subst e; omega)
  have cub2 : ∀ {v}, G.dist x v ≤ 2 → G.degree v = 3 := fun dv => cub3 (by omega)
  by_cases hb3_1 : surplus G x 3 = 1
  · -- ==================== Step 1a: `b₃ = 1, a₃ = 0, b₄ = 1` ====================
    obtain ⟨m3, hm3⟩ := even_horiz (G := G) x 3
    have h3z : horiz G x 3 = 0 := by omega
    have hb4 : surplus G x 4 = 1 := by omega
    obtain ⟨f₀, hM₀⟩ := MergedTree.exists_mtree hc cub2 h1 h2 b2 H.no4 hb3_1
    obtain ⟨rlist₀, -, hr_nd, hr_len, hr_v, -⟩ := MixedHub43.fold_extract_mtree hc hM₀ H.no4 H.no8
    have hr1 : rlist₀.length = 1 := by omega
    match hrl : rlist₀, hr1 with
    | [t₀], _ =>
      have hv0 := hr_v t₀ (by simp)
      have hok := lookupT0_mfold_ok t₀.2 hv0.2.1
      set r := lookupT0_mfold t₀.2.1 t₀.2.2
      obtain ⟨hrep, hmap_e⟩ := hok
      have hσ := isMAut_mAut r.1
      have hM₁ := SingleHubHex41.isMTree_comp hM₀ hσ
      have hrep_v : 11 ≤ r.2.1 ∧ r.2.1 < r.2.2 ∧ r.2.2 < 21 := by
        rcases hrep with heq | heq <;> rw [heq] <;> decide
      have hmap_f : mapsEdgeSet (mAut r.1) [r.2] [t₀.2] = true := by simp [mapsEdgeSet, hmap_e]
      obtain ⟨rlist₁, hsnd₁, hnd₁, hv₁⟩ := MixedHub43.mfold_transfer hM₀ hσ
        (fun e he => by simp at he; subst he; exact hrep_v) hr_nd
        (fun t ht => let hv := hr_v t ht; ⟨hv.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2⟩)
        hmap_f (List.nodup_singleton _)
      -- Helper to build a chart labelling `g` for `MergedChart.E [] [] [fd]` (`fd ∈ {(11,12), (17,19)}`)
      have mkChart : ∀ (f : ℕ → V) (hM : IsMTree G x f) (fd : ℕ × ℕ) (hfd : fd = (11, 12) ∨ fd = (17, 19))
          (rl : List (V × ℕ × ℕ)) (hsnd : rl.map Prod.snd = [fd]) (hnd : (rl.map Prod.fst).Nodup)
          (hv : ∀ t ∈ rl, G.dist x t.1 = 4 ∧ 11 ≤ t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 21 ∧
            G.Adj t.1 (f t.2.1) ∧ G.Adj t.1 (f t.2.2)),
          ∃ g : ℕ → V, (∀ i < 21, g i = f i) ∧
            (∀ e ∈ MergedChart.E [] [] [fd], e.1 < 41 ∧ e.2 < 41) ∧
            (∀ e ∈ MergedChart.E [] [] [fd], G.Adj (g e.1) (g e.2)) ∧
            (∀ i ∈ mcl, ∀ w, G.Adj (g i) w → ∃ j, ((i, j) ∈ MergedChart.E [] [] [fd] ∨ (j, i) ∈ MergedChart.E [] [] [fd]) ∧ w = g j) ∧
            (∀ i < 41, i ∉ mcl → 4 ≤ G.dist (g 0) (g i)) ∧
            (∀ w, G.dist x w = 4 → ∃ i, 21 ≤ i ∧ i < 41 ∧ g i = w) ∧
            (∀ t, rl = [t] → g 21 = t.1) ∧
            (∀ w, G.dist x w = 4 → G.Adj (f 10) w → g 22 = w) := by
        intro f hM fd hfd rl hsnd hnd hv
        have hdeg : ∀ l, 10 ≤ l → l < 21 → G.degree (f l) = 3 + excessOf [] l := fun l hl1 hl2 => by
          simp [excessOf]; exact cub3 (le_of_eq (hM.dist_three hl1 hl2))
        have hno_hor : ∀ a b, 10 ≤ a → a < b → b < 21 → G.Adj (f a) (f b) → (a, b) ∈ ([] : List (ℕ × ℕ)) :=
          fun a b ha hab hb hadj => absurd hadj (not_adj_of_horiz_eq_zero h3z (hM.dist_three ha (by omega)) (hM.dist_three (by omega) hb))
        have hn41 : 21 + rl.length + (MergedChart.freshSlots [] [] (rl.map Prod.snd)).length = 41 := by
          rw [show rl.length = 1 by rw [← List.length_map Prod.snd, hsnd]; rfl, hsnd]
          rcases hfd with rfl | rfl <;> decide
        obtain ⟨g, hgt, hEr, hE, hCl, hfar, hsurj, hg10⟩ := MergedChart.exists_labels hc hM
          (n := 41) (near := []) (hor := []) (rlist := rl) hdeg List.nodup_nil
          (fun _ hm => by cases hm) (fun _ hm => by cases hm) hno_hor hnd hv
          (fun r' dr' => MixedHub43.nbrAt_le_two_of_mtree hc hM H.no4 H.no8 dr') hn41
        rw [hsnd] at hEr hE hCl hg10
        have hg21 : ∀ t, rl = [t] → g 21 = t.1 := by
          intro t hrl'
          have hv_t := hv t (hrl' ▸ by simp)
          have ht2 : t.2 = fd := by have := congrArg (List.map Prod.snd) hrl'; rw [hsnd] at this; simpa using this.symm
          have ha1 : G.Adj (g fd.1) t.1 := by
            have hlt : fd.1 < 21 := by rcases hfd with rfl | rfl <;> decide
            rw [hgt _ hlt, ← ht2]; exact hv_t.2.2.2.2.1.symm
          have ha2 : G.Adj (g fd.2) t.1 := by
            have hlt : fd.2 < 21 := by rcases hfd with rfl | rfl <;> decide
            rw [hgt _ hlt, ← ht2]; exact hv_t.2.2.2.2.2.symm
          have hfd_lt1 : fd.1 < 21 := by rcases hfd with rfl | rfl <;> decide
          have hfd_lt2 : fd.2 < 21 := by rcases hfd with rfl | rfl <;> decide
          obtain ⟨j1, hj1, eq1⟩ := hCl fd.1 (List.mem_range.mpr hfd_lt1) t.1 ha1
          obtain ⟨j2, hj2, eq2⟩ := hCl fd.2 (List.mem_range.mpr hfd_lt2) t.1 ha2
          have hb := Completion.bijective_of_labelling g hEr hCl hfar (by omega) H.diam H.card
          have hj1_lt : j1 < 41 := by rcases hj1 with h | h; exact (hEr _ h).2; exact (hEr _ h).1
          have hj2_lt : j2 < 41 := by rcases hj2 with h | h; exact (hEr _ h).2; exact (hEr _ h).1
          have ej12 : j1 = j2 := congrArg Fin.val (hb.1 (a₁ := ⟨j1, hj1_lt⟩) (a₂ := ⟨j2, hj2_lt⟩) (eq1.symm.trans eq2))
          rw [← ej12] at hj2
          have h21 : j1 = 21 := by
            have hfin : ∀ j ∈ List.range 41,
                ((fd.1, j) ∈ MergedChart.E [] [] [fd] ∨ (j, fd.1) ∈ MergedChart.E [] [] [fd]) →
                ((fd.2, j) ∈ MergedChart.E [] [] [fd] ∨ (j, fd.2) ∈ MergedChart.E [] [] [fd]) →
                j = 21 := by rcases hfd with rfl | rfl <;> decide +kernel
            exact hfin j1 (List.mem_range.mpr hj1_lt) hj1 hj2
          rw [← h21]; exact eq1.symm
        have hg22 : ∀ w, G.dist x w = 4 → G.Adj (f 10) w → g 22 = w := fun w dw haw => by
          have hcap : MergedChart.freshCap [] [] [fd] 10 = 1 := by rcases hfd with rfl | rfl <;> decide
          exact hg10 w dw haw hcap
        exact ⟨g, hgt, hEr, hE, hCl, hfar, hsurj, hg21, hg22⟩
      rcases hrep with h1112 | h1719
      · -- Subcase 1a-1: fold `(11, 12)` (universal over all rim!)
        rw [h1112] at hsnd₁
        obtain ⟨g, -, hEr, hE, hCl, hfar, hsurj, -, -⟩ := mkChart _ hM₁ (11, 12) (Or.inl rfl) rlist₁ hsnd₁ hnd₁ hv₁
        obtain ⟨ph, hph1, hph2, hgph⟩ := hsurj h hxh
        obtain ⟨pk, hpk1, hpk2, hgpk⟩ := hsurj k hxk
        have hph_m : ph ∈ mAllRim 41 := List.mem_map.mpr ⟨ph - 21, List.mem_range.mpr (by omega), by omega⟩
        have hpk_m : pk ∈ mAllRim 41 := List.mem_map.mpr ⟨pk - 21, List.mem_range.mpr (by omega), by omega⟩
        exact H.false_of_chart_labels_init0 g hEr hE hCl hfar hph2 hpk2 hgph hgpk
          (ref_11_12 ph pk hph_m hpk_m)
      · -- Subcase 1a-2: fold `(17, 19)`
        rw [h1719] at hsnd₁
        have hrl1_len : rlist₁.length = 1 := by rw [← List.length_map Prod.snd, hsnd₁]; rfl
        match hrl1 : rlist₁, hrl1_len with
        | [t₁], _ =>
          obtain ⟨g₀, hgt₀, hEr₀, hE₀, hCl₀, hfar₀, hsurj₀, hg21₀, hg22₀⟩ :=
            mkChart _ hM₁ (17, 19) (Or.inr rfl) [t₁] (by simpa [hrl1] using hsnd₁) hnd₁ hv₁
          obtain ⟨ph₀, hph01, hph02, hgph₀⟩ := hsurj₀ h hxh
          obtain ⟨pk₀, hpk01, hpk02, hgpk₀⟩ := hsurj₀ k hxk
          have h21_eq : g₀ 21 = t₁.1 := hg21₀ t₁ rfl
          -- Bulk case: neither hub is at `21` or `22`!
          by_cases hbulk : (ph₀ ≠ 21 ∧ ph₀ ≠ 22) ∧ (pk₀ ≠ 21 ∧ pk₀ ≠ 22)
          · have hph_m : ph₀ ∈ rimNo2122 :=
              List.mem_filter.mpr ⟨List.mem_map.mpr ⟨ph₀ - 21, List.mem_range.mpr (by omega), by omega⟩, by simp [hbulk.1.1, hbulk.1.2]⟩
            have hpk_m : pk₀ ∈ rimNo2122 :=
              List.mem_filter.mpr ⟨List.mem_map.mpr ⟨pk₀ - 21, List.mem_range.mpr (by omega), by omega⟩, by simp [hbulk.2.1, hbulk.2.2]⟩
            exact H.false_of_chart_labels_init0 g₀ hEr₀ hE₀ hCl₀ hfar₀ hph02 hpk02 hgph₀ hgpk₀
              (ref_17_19_bulk ph₀ pk₀ hph_m hpk_m)
          -- Pair `{21, 22}` case:
          by_cases h2122 : (ph₀ = 21 ∧ pk₀ = 22) ∨ (ph₀ = 22 ∧ pk₀ = 21)
          · rcases h2122 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact H.false_of_chart_labels_init0 g₀ hEr₀ hE₀ hCl₀ hfar₀ (by decide) (by decide) hgph₀ hgpk₀ ref_17_19_21_22_45
            · exact H.false_of_chart_labels_init0_swap g₀ hEr₀ hE₀ hCl₀ hfar₀ (by decide) (by decide) hgph₀ hgpk₀ ref_17_19_21_22_54
          -- Otherwise one hub sits in `{21, 22}` and the other hub `w` sits outside `{21, 22}`!
          -- Helper: given a rim vertex `w` (`G.dist x w = 4`, `w ≠ t₁.1`, `¬G.Adj (f₁ 10) w`),
          -- normalize `w` to `q' ∈ [23, 25, 35, 36]` while preserving `g 21 = t₁.1` and `g 22 = g₀ 22`!
          have normOther : ∀ (w : V), G.dist x w = 4 → w ≠ t₁.1 → w ≠ g₀ 22 →
              ∃ (g : ℕ → V) (q' : ℕ), q' ∈ [23, 25, 35, 36] ∧ g q' = w ∧
                g 21 = g₀ 21 ∧ g 22 = g₀ 22 ∧
                (∀ e ∈ MergedChart.E [] [] [(17, 19)], e.1 < 41 ∧ e.2 < 41) ∧
                (∀ e ∈ MergedChart.E [] [] [(17, 19)], G.Adj (g e.1) (g e.2)) ∧
                (∀ i ∈ mcl, ∀ z, G.Adj (g i) z → ∃ j, ((i, j) ∈ MergedChart.E [] [] [(17, 19)] ∨ (j, i) ∈ MergedChart.E [] [] [(17, 19)]) ∧ z = g j) ∧
                (∀ i < 41, i ∉ mcl → 4 ≤ G.dist (g 0) (g i)) := by
            intro w dw hw21 hw22
            obtain ⟨p, hpw, dp⟩ := exists_parent hc x (v := w) (by omega)
            obtain ⟨lw, hlw1, hlw2, rfl⟩ := hM₁.cover₃ hc (by omega : G.dist x p = 3)
            have hlw_ne10 : lw ≠ 10 := fun e => hw22 (by subst e; exact (hg22₀ w dw hpw).symm)
            have hlw_mem : lw ∈ [11, 12, 13, 14, 15, 16, 17, 18, 19, 20] := by simp; omega
            have hst := stab1719Norm_ok lw hlw_mem
            set sn := stab1719Norm lw
            have hσs := isMAut_mAut sn.1
            have hM₂ := SingleHubHex41.isMTree_comp hM₁ hσs
            have hmap_s : mapsEdgeSet (mAut sn.1) [(17, 19)] [(17, 19)] = true := by simp [mapsEdgeSet, hst.2.1]
            obtain ⟨rlist₂, hsnd₂, hnd₂, hv₂⟩ := MixedHub43.mfold_transfer hM₁ hσs
              (by decide : ∀ e ∈ [(17, 19)], 11 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 21)
              hnd₁ (fun t ht => let hv := hv₁ t ht; ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2⟩)
              (by simpa [hrl1, hsnd₁] using hmap_s) (List.nodup_singleton _)
            have hrl2_len : rlist₂.length = 1 := by rw [← List.length_map Prod.snd, hsnd₂]; rfl
            match hrl2 : rlist₂, hrl2_len with
            | [t₂], _ =>
              -- `t₂.1 = t₁.1` (unique fold vertex in `G`)
              have ht2_eq : t₂.1 = t₁.1 := by
                have v2 := hv₂ t₂ (by simp)
                have v1 := hv₁ t₁ (by simp)
                have ht2_snd : t₂.2 = (17, 19) := by
                  have : [t₂.2] = [(17, 19)] := by simpa [hrl2] using hsnd₂
                  exact (List.cons.inj this).1
                have ht1_snd : t₁.2 = (17, 19) := by
                  have : [t₁.2] = [(17, 19)] := by simpa [hrl1] using hsnd₁
                  exact (List.cons.inj this).1
                rw [ht2_snd] at v2; rw [ht1_snd] at v1
                by_contra hne
                have ha1 : G.Adj t₂.1 ((f₀ ∘ mAut r.1) (mAut sn.1 17)) := v2.2.2.2.2.1
                have ha2 : G.Adj t₂.1 ((f₀ ∘ mAut r.1) (mAut sn.1 19)) := v2.2.2.2.2.2
                rcases MixedHub43.normEdge_eq_iff hst.2.1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
                · rw [e1] at ha1; rw [e2] at ha2
                  exact MixedHub43.mfold_pair_ne hM₁ H.no4 hne (by decide) (by decide) (by decide) ha1 ha2 v1.2.2.2.2.1 v1.2.2.2.2.2
                · rw [e1] at ha1; rw [e2] at ha2
                  exact MixedHub43.mfold_pair_ne hM₁ H.no4 hne (by decide) (by decide) (by decide) ha2 ha1 v1.2.2.2.2.1 v1.2.2.2.2.2
              obtain ⟨g₂, hgt₂, hEr₂, hE₂, hCl₂, hfar₂, _, hg21₂, hg22₂⟩ :=
                mkChart _ hM₂ (17, 19) (Or.inr rfl) [t₂] (by simpa [hrl2] using hsnd₂) hnd₂ hv₂
              have hg2_21 : g₂ 21 = g₀ 21 := (hg21₂ t₂ rfl).trans (ht2_eq.trans h21_eq.symm)
              -- `g₂ 22 = g₀ 22` since both are the unique rim child of `f₁ 10 = f₂ 10`!
              have hg2_22 : g₂ 22 = g₀ 22 := by
                have h10_22 : (10, 22) ∈ MergedChart.E [] [] [(17, 19)] := by decide
                have ha0 : G.Adj ((f₀ ∘ mAut r.1) 10) (g₀ 22) := by
                  have := hE₀ (10, 22) h10_22
                  rwa [hgt₀ 10 (by decide)] at this
                have hd22 : G.dist x (g₀ 22) = 4 := by
                  have hge := hfar₀ 22 (by decide) (by decide)
                  rw [hgt₀ 0 (by decide), hM₁.root] at hge
                  have hle := H.diam.2 x (g₀ 22)
                  omega
                have ha2 : G.Adj (((f₀ ∘ mAut r.1) ∘ mAut sn.1) 10) (g₀ 22) := by
                  change G.Adj ((f₀ ∘ mAut r.1) (mAut sn.1 10)) (g₀ 22); rwa [mAut_fix10]
                exact hg22₂ (g₀ 22) hd22 ha2
              -- Locate `w = g₂ q` via `hCl₂ sn.2`!
              have hsn_lt : sn.2 < 21 := by have := hst.1; simp at this; omega
              have hlw'_adj : G.Adj (g₂ sn.2) w := by
                rw [hgt₂ sn.2 hsn_lt]; change G.Adj ((f₀ ∘ mAut r.1) (mAut sn.1 sn.2)) w
                rw [hst.2.2]; exact hpw
              obtain ⟨q, hq_e, hq_eq⟩ := hCl₂ sn.2 (List.mem_range.mpr hsn_lt) w hlw'_adj
              have hq_ge21 : 21 ≤ q := by
                by_contra hlt; have hlt21 : q < 21 := by omega
                have hd := hM₂.dist q hlt21; have hl := MergedTree.mlayer_le_three q hlt21
                rw [← hgt₂ q hlt21, ← hq_eq] at hd; omega
              have hq_lt41 : q < 41 := by rcases hq_e with h | h; exact (hEr₂ _ h).2; exact (hEr₂ _ h).1
              have hq_ne21 : q ≠ 21 := fun e => hw21 (by rw [hq_eq, e, hg2_21, h21_eq])
              have hq_mem : q ∈ [23, 24, 25, 26, 35, 36, 37] :=
                rim_children_1719 sn.2 hst.1 q (List.mem_range.mpr hq_lt41) hq_ge21 hq_ne21 hq_e
              -- Swap second sibling (`24→23`, `26→25`, `37→36`) if needed!
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_mem
              rcases hq_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨g₂, 23, by decide, hq_eq.symm, hg2_21, hg2_22, hEr₂, hE₂, hCl₂, hfar₂⟩
              · obtain ⟨hE₃, hCl₃, hfar₃⟩ := swap_rim_labels (a := 23) (b := 24)
                  (by decide) (by decide) (by decide) (by decide) swap_sym_23_24 hE₂ hCl₂ hfar₂ (by decide)
                exact ⟨_, 23, by decide, by simpa using hq_eq.symm, by simpa using hg2_21, by simpa using hg2_22, hEr₂, hE₃, hCl₃, hfar₃⟩
              · exact ⟨g₂, 25, by decide, hq_eq.symm, hg2_21, hg2_22, hEr₂, hE₂, hCl₂, hfar₂⟩
              · obtain ⟨hE₃, hCl₃, hfar₃⟩ := swap_rim_labels (a := 25) (b := 26)
                  (by decide) (by decide) (by decide) (by decide) swap_sym_25_26 hE₂ hCl₂ hfar₂ (by decide)
                exact ⟨_, 25, by decide, by simpa using hq_eq.symm, by simpa using hg2_21, by simpa using hg2_22, hEr₂, hE₃, hCl₃, hfar₃⟩
              · exact ⟨g₂, 35, by decide, hq_eq.symm, hg2_21, hg2_22, hEr₂, hE₂, hCl₂, hfar₂⟩
              · exact ⟨g₂, 36, by decide, hq_eq.symm, hg2_21, hg2_22, hEr₂, hE₂, hCl₂, hfar₂⟩
              · obtain ⟨hE₃, hCl₃, hfar₃⟩ := swap_rim_labels (a := 36) (b := 37)
                  (by decide) (by decide) (by decide) (by decide) swap_sym_36_37 hE₂ hCl₂ hfar₂ (by decide)
                exact ⟨_, 36, by decide, by simpa using hq_eq.symm, by simpa using hg2_21, by simpa using hg2_22, hEr₂, hE₃, hCl₃, hfar₃⟩
          -- Dispatch the 4 remaining cases (`ph₀ ∈ {21, 22}` or `pk₀ ∈ {21, 22}`):
          have hne_pk21 : pk₀ ≠ 21 → k ≠ t₁.1 := fun hne eq =>
            hne (by
              have hb := Completion.bijective_of_labelling g₀ hEr₀ hCl₀ hfar₀ (by omega) H.diam H.card
              exact congrArg Fin.val (hb.1 (a₁ := ⟨pk₀, hpk02⟩) (a₂ := ⟨21, by decide⟩) (hgpk₀.trans (eq.trans h21_eq.symm))))
          have hne_pk22 : pk₀ ≠ 22 → k ≠ g₀ 22 := fun hne eq =>
            hne (by
              have hb := Completion.bijective_of_labelling g₀ hEr₀ hCl₀ hfar₀ (by omega) H.diam H.card
              exact congrArg Fin.val (hb.1 (a₁ := ⟨pk₀, hpk02⟩) (a₂ := ⟨22, by decide⟩) (hgpk₀.trans eq)))
          have hne_ph21 : ph₀ ≠ 21 → h ≠ t₁.1 := fun hne eq =>
            hne (by
              have hb := Completion.bijective_of_labelling g₀ hEr₀ hCl₀ hfar₀ (by omega) H.diam H.card
              exact congrArg Fin.val (hb.1 (a₁ := ⟨ph₀, hph02⟩) (a₂ := ⟨21, by decide⟩) (hgph₀.trans (eq.trans h21_eq.symm))))
          have hne_ph22 : ph₀ ≠ 22 → h ≠ g₀ 22 := fun hne eq =>
            hne (by
              have hb := Completion.bijective_of_labelling g₀ hEr₀ hCl₀ hfar₀ (by omega) H.diam H.card
              exact congrArg Fin.val (hb.1 (a₁ := ⟨ph₀, hph02⟩) (a₂ := ⟨22, by decide⟩) (hgph₀.trans eq)))
          by_cases hp21 : ph₀ = 21
          · have hpk_n21 : pk₀ ≠ 21 := fun e => H.ne (by rw [← hgph₀, ← hgpk₀, hp21, e])
            have hpk_n22 : pk₀ ≠ 22 := fun e => h2122 (Or.inl ⟨hp21, e⟩)
            obtain ⟨g, q', hq', hgq', hg21', -, hEr', hE', hCl', hfar'⟩ :=
              normOther k hxk (hne_pk21 hpk_n21) (hne_pk22 hpk_n22)
            have hq_lt : q' < 41 := by simp at hq'; omega
            exact H.false_of_chart_labels_init0 g hEr' hE' hCl' hfar' (by decide) hq_lt
              (hg21'.trans (hp21 ▸ hgph₀)) hgq' (ref_17_19_21_45 q' hq')
          · by_cases hp22 : ph₀ = 22
            · have hpk_n21 : pk₀ ≠ 21 := fun e => h2122 (Or.inr ⟨hp22, e⟩)
              have hpk_n22 : pk₀ ≠ 22 := fun e => H.ne (by rw [← hgph₀, ← hgpk₀, hp22, e])
              obtain ⟨g, q', hq', hgq', -, hg22', hEr', hE', hCl', hfar'⟩ :=
                normOther k hxk (hne_pk21 hpk_n21) (hne_pk22 hpk_n22)
              have hgh' : g 22 = h := hg22'.trans (hp22 ▸ hgph₀)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
              rcases hq' with rfl | rfl | rfl | rfl
              · exact H.false_of_chart_labels_init0 g hEr' hE' hCl' hfar' (by decide) (by decide) hgh' hgq'
                  (ref_17_19_22_23 22 23 (by decide) (by decide))
              · exact H.false_of_chart_labels_init0 g hEr' hE' hCl' hfar' (by decide) (by decide) hgh' hgq'
                  (ref_17_19_22_25 22 25 (by decide) (by decide))
              · exact H.false_of_chart_labels_init0 g hEr' hE' hCl' hfar' (by decide) (by decide) hgh' hgq'
                  (ref_17_19_22_35 22 35 (by decide) (by decide))
              · exact H.false_of_chart_labels_init0 g hEr' hE' hCl' hfar' (by decide) (by decide) hgh' hgq'
                  (ref_17_19_22_36 22 36 (by decide) (by decide))
            · by_cases hk21 : pk₀ = 21
              · obtain ⟨g, q', hq', hgq', hg21', -, hEr', hE', hCl', hfar'⟩ :=
                  normOther h hxh (hne_ph21 hp21) (hne_ph22 hp22)
                have hq_lt : q' < 41 := by simp at hq'; omega
                exact H.false_of_chart_labels_init0_swap g hEr' hE' hCl' hfar' hq_lt (by decide)
                  hgq' (hg21'.trans (hk21 ▸ hgpk₀)) (ref_17_19_21_54 q' hq')
              · have hk22 : pk₀ = 22 := by
                  by_contra hne; exact hbulk ⟨⟨hp21, hp22⟩, ⟨hk21, hne⟩⟩
                obtain ⟨g, q', hq', hgq', -, hg22', hEr', hE', hCl', hfar'⟩ :=
                  normOther h hxh (hne_ph21 hp21) (hne_ph22 hp22)
                have hgk' : g 22 = k := hg22'.trans (hk22 ▸ hgpk₀)
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
                rcases hq' with rfl | rfl | rfl | rfl
                · exact H.false_of_chart_labels_init0 g hEr' hE' hCl' hfar' (by decide) (by decide) hgq' hgk'
                    (ref_17_19_22_23 23 22 (by decide) (by decide))
                · exact H.false_of_chart_labels_init0 g hEr' hE' hCl' hfar' (by decide) (by decide) hgq' hgk'
                    (ref_17_19_22_25 25 22 (by decide) (by decide))
                · exact H.false_of_chart_labels_init0 g hEr' hE' hCl' hfar' (by decide) (by decide) hgq' hgk'
                    (ref_17_19_22_35 35 22 (by decide) (by decide))
                · exact H.false_of_chart_labels_init0 g hEr' hE' hCl' hfar' (by decide) (by decide) hgq' hgk'
                    (ref_17_19_22_36 36 22 (by decide) (by decide))
  · -- ==================== Step 1b: `b₃ = 0, 2 a₃ + b₄ = 5` ====================
    have hb3_0 : surplus G x 3 = 0 := by omega
    obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc', -⟩ :=
      exists_three_nbrs (cub2 (by rw [SimpleGraph.dist_self]; omega))
    obtain ⟨f₀, hT₀, -, -, -⟩ := exists_isTree hc cub2 h1 h2 b2 hb3_0 ha hb hc' hab hac hbc
    obtain ⟨hor₀, -, hhor_nd, hhor_len, hhor_v, hhor_all⟩ := MixedHub43.horiz_extract_tree hc hT₀
    obtain ⟨rlist₀, hr_sub, hr_nd, hr_len, hr_v, hr_all⟩ := MixedHub43.fold_extract_tree hc hT₀ H.no4 H.no8
    have hnd_f : hasDisjointFoldsTree (rlist₀.map Prod.snd) = false :=
      H.hasDisjointFoldsTree_eq_false hT₀ hr_nd fun t ht =>
        let hv := hr_v t ht; ⟨hv.1, hv.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2⟩
    have hfc_le : ∀ br, foldCountTree (rlist₀.map Prod.snd) br ≤ 2 := fun br =>
      foldCountTree_le_two hr_sub hnd_f br
    have hsum5 : 2 * hor₀.length + rlist₀.length = 5 := by omega
    by_cases h0h : hor₀.length = 0
    · -- **Subcase `(0, 5)`:** analytically impossible (two branches have 2 folds → both see `h` → `C₈`)!
      have hr5 : rlist₀.length = 5 := by omega
      have htot : foldCountTree (rlist₀.map Prod.snd) 1 + foldCountTree (rlist₀.map Prod.snd) 2 +
          foldCountTree (rlist₀.map Prod.snd) 3 = 5 := by
        rw [foldCountTree_sum hr_sub, List.length_map, hr5]
      have hfc1 := hfc_le 1; have hfc2 := hfc_le 2; have hfc3 := hfc_le 3
      have hsee_h : ∀ br, 0 < br → br < 4 → foldCountTree (rlist₀.map Prod.snd) br = 2 →
          G.dist (f₀ br) h = 3 := by
        intro br _ _ h2br
        have hlen2 : (rlist₀.filter fun t => anc t.2.1 == br).length = 2 := by
          unfold foldCountTree at h2br; rw [List.filter_map, List.length_map] at h2br; exact h2br
        match hfl : rlist₀.filter fun t => anc t.2.1 == br, hlen2 with
        | [], h => rw [hfl] at h; simp at h
        | [_], h => rw [hfl] at h; simp at h
        | _ :: _ :: _ :: _, h => rw [hfl] at h; simp at h
        | [t₁, t₂], _ =>
          have hnd_s : ((rlist₀.filter fun t => anc t.2.1 == br).map Prod.fst).Nodup :=
            hr_nd.sublist (List.filter_sublist.map Prod.fst)
          rw [hfl, List.map_cons, List.map_cons, List.nodup_cons] at hnd_s
          have hr12 : t₁.1 ≠ t₂.1 := fun e => hnd_s.1 (by simp [e])
          have m1 : t₁ ∈ rlist₀.filter fun t => anc t.2.1 == br := hfl ▸ by simp
          have m2 : t₂ ∈ rlist₀.filter fun t => anc t.2.1 == br := hfl ▸ by simp
          rw [List.mem_filter, beq_iff_eq] at m1 m2
          have v1 := hr_v t₁ m1.1; have v2 := hr_v t₂ m2.1
          have h3 := H.two_folds_force_t3_t0 hT₀ hxh hxk b2 hb3_0 v1.1 v2.1 hr12
            v1.2.2.1 v1.2.2.2.1 v1.2.2.2.2.1 v2.2.2.1 v2.2.2.2.1 v2.2.2.2.2.1 (m1.2.trans m2.2.symm)
            v1.2.2.2.2.2.2.1 v1.2.2.2.2.2.2.2 v2.2.2.2.2.2.2.1 v2.2.2.2.2.2.2.2
          rw [m1.2] at h3; exact h3.1
      by_cases c1 : foldCountTree (rlist₀.map Prod.snd) 1 = 2
      · by_cases c2 : foldCountTree (rlist₀.map Prod.snd) 2 = 2
        · exact H.no_both_see_rim_tree hT₀ b2 hb3_0 (by decide) (by decide) (by decide) (by decide) (by decide)
            hxh (hsee_h 1 (by decide) (by decide) c1) (hsee_h 2 (by decide) (by decide) c2)
        · have c3 : foldCountTree (rlist₀.map Prod.snd) 3 = 2 := by omega
          exact H.no_both_see_rim_tree hT₀ b2 hb3_0 (by decide) (by decide) (by decide) (by decide) (by decide)
            hxh (hsee_h 1 (by decide) (by decide) c1) (hsee_h 3 (by decide) (by decide) c3)
      · have c2 : foldCountTree (rlist₀.map Prod.snd) 2 = 2 := by omega
        have c3 : foldCountTree (rlist₀.map Prod.snd) 3 = 2 := by omega
        exact H.no_both_see_rim_tree hT₀ b2 hb3_0 (by decide) (by decide) (by decide) (by decide) (by decide)
          hxh (hsee_h 2 (by decide) (by decide) c2) (hsee_h 3 (by decide) (by decide) c3)
    · by_cases h1h : hor₀.length = 1
      · -- **Subcase `(1, 3)`:** split into `1+1+1` and `2+1+0`!
        have hr3 : rlist₀.length = 3 := by omega
        match hrl : rlist₀, hr3 with
        | [t₁, t₂, t₃], _ =>
          have hsub3 : [t₁.2, t₂.2, t₃.2].Sublist validFolds := by simpa using hr_sub
          have hvf_nd := MixedHub43.validFolds_nodup
          have hvf_len : validFolds.length = 12 := by decide
          have m1 : t₁.2 ∈ validFolds := hsub3.subset (by simp)
          have m2 : t₂.2 ∈ validFolds := hsub3.subset (by simp)
          have m3 : t₃.2 ∈ validFolds := hsub3.subset (by simp)
          have hij := sublist_idx_lt hvf_nd ((List.Sublist.cons_cons t₁.2 (List.Sublist.cons_cons t₂.2 (List.nil_sublist [t₃.2]))).trans hsub3)
          have hjk := sublist_idx_lt hvf_nd ((List.Sublist.cons t₁.2 (List.Sublist.cons_cons t₂.2 (List.Sublist.cons_cons t₃.2 .slnil))).trans hsub3)
          have hk12 : validFolds.idxOf t₃.2 < 12 := hvf_len ▸ List.idxOf_lt_length_of_mem m3
          set i := validFolds.idxOf t₁.2; set j := validFolds.idxOf t₂.2; set k' := validFolds.idxOf t₃.2
          have hget : ∀ e ∈ validFolds, validFolds.getD (validFolds.idxOf e) (10, 12) = e := fun e he => by
            rw [List.getD_eq_getElem?_getD, List.getElem?_idxOf he]; rfl
          have hgi := hget t₁.2 m1; have hgj := hget t₂.2 m2; have hgk := hget t₃.2 m3
          by_cases h111 : foldCountTree [t₁.2, t₂.2, t₃.2] 1 = 1 ∧
              foldCountTree [t₁.2, t₂.2, t₃.2] 2 = 1 ∧ foldCountTree [t₁.2, t₂.2, t₃.2] 3 = 1
          · -- **Subcase `1h3f (1+1+1)`**
            have hcode := lookupT0_f111_ok i (List.mem_range.mpr (by omega)) j (List.mem_range.mpr (by omega))
              k' (List.mem_range.mpr hk12) hij hjk (by rw [hgi, hgj, hgk]; exact h111.1)
              (by rw [hgi, hgj, hgk]; exact h111.2.1) (by rw [hgi, hgj, hgk]; exact h111.2.2)
            rw [hgi, hgj, hgk] at hcode
            set c₀ := lookupT0_f111 i j k'
            have hσ₀ := isAut_fullAut c₀
            have hT₁ := hT₀.comp hσ₀
            obtain ⟨rlist₁, hsnd₁, hnd₁, hv₁, hall₁⟩ := MixedHub43.fold_transfer hT₀ hσ₀
              (by decide : ∀ e ∈ [(10, 12), (14, 16), (18, 20)], 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 ∧ anc e.1 = anc e.2)
              hr_nd (fun t ht => let hv := hr_v t ht; ⟨hv.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2⟩)
              hr_all (by simpa using hcode) (by decide) H.no4
            obtain ⟨hor₁, -, hhor1_nd, hhor1_len, hhor1_v, hhor1_all⟩ := MixedHub43.horiz_extract_tree hc hT₁
            have h1h₁ : hor₁.length = 1 := by omega
            match hhl : hor₁, h1h₁ with
            | [e₁], _ =>
              have he₁ := hhor1_v e₁ (by simp)
              have hcross : e₁ ∈ allHorCross := by
                have hne_anc : anc e₁.1 ≠ anc e₁.2 := by
                  intro hsame
                  have hr1_len : rlist₁.length = 3 := by rw [← List.length_map Prod.snd, hsnd₁]; decide
                  match hrl1 : rlist₁, hr1_len with
                  | [s₁, s₂, s₃], _ =>
                    have hmap_eq : [s₁.2, s₂.2, s₃.2] = [(10, 12), (14, 16), (18, 20)] := by simpa [hrl1] using hsnd₁
                    have ha_rng := anc_of_three e₁.1 (by omega) he₁.1
                    have hpick : ∃ s ∈ [s₁, s₂, s₃], anc s.2.1 = anc e₁.1 := by
                      have hs123 : s₁.2 = (10, 12) ∧ s₂.2 = (14, 16) ∧ s₃.2 = (18, 20) := by
                        simp only [List.cons.injEq] at hmap_eq; exact ⟨hmap_eq.1, hmap_eq.2.1, hmap_eq.2.2.1⟩
                      have : anc e₁.1 = 1 ∨ anc e₁.1 = 2 ∨ anc e₁.1 = 3 := by omega
                      rcases this with h | h | h
                      · exact ⟨s₁, by simp, by rw [hs123.1, h]; decide⟩
                      · exact ⟨s₂, by simp, by rw [hs123.2.1, h]; decide⟩
                      · exact ⟨s₃, by simp, by rw [hs123.2.2, h]; decide⟩
                    obtain ⟨s, hs_m, hs_anc⟩ := hpick
                    have hvs := hv₁ s (hrl1 ▸ hs_m)
                    exact H.no_l3_edge_in_fold_branch_t0 hT₁ hxh hxk b2 hb3_0 hvs.1 hvs.2.1 hvs.2.2.1 hvs.2.2.2.1
                      hvs.2.2.2.2.2.1 hvs.2.2.2.2.2.2 he₁.1 he₁.2.1 he₁.2.2.1 hs_anc.symm (hsame.symm.trans hs_anc.symm) he₁.2.2.2
                have hfin : ∀ a ∈ TreeChart.parents, ∀ b ∈ TreeChart.parents, a < b → anc a ≠ anc b → (a, b) ∈ allHorCross := by decide +kernel
                exact hfin e₁.1 (TreeChart.mem_parents_iff.mpr ⟨he₁.1, by omega⟩)
                  e₁.2 (TreeChart.mem_parents_iff.mpr ⟨by omega, he₁.2.2.1⟩) he₁.2.1 hne_anc
              have hfeas₁ : isFeas [] [e₁] [(10, 12), (14, 16), (18, 20)] = true := by
                have hf := MixedHub43.isFeas_of_tree hT₁ (near := []) (hor := [e₁]) (rlist := rlist₁)
                  (fun l hl1 hl2 => by simp [excessOf]; exact cub3 (le_of_eq (hT₁.dists_three hl1 hl2).1))
                  hhor1_nd hhor1_v hnd₁
                  (fun t ht => let hv := hv₁ t ht; ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2⟩)
                rwa [hsnd₁] at hf
              have hok := lookupT0_111_ok e₁ hcross hfeas₁
              set r := lookupT0_111 e₁.1 e₁.2
              obtain ⟨hr_mem, hr_f, hr_e⟩ := hok
              obtain ⟨hr1, hr2, hr3, hrn⟩ := orbits111_spec r.2 hr_mem
              have hσ₁ := isAut_fullAut r.1
              have hT₂ := hT₁.comp hσ₁
              have hmap_h : mapsEdgeSet (fullAut r.1) [r.2] [e₁] = true := by simp [mapsEdgeSet, hr_e]
              obtain ⟨hhor2_adj, hhor2_all⟩ := MixedHub43.horiz_transfer hT₁ hσ₁ hmap_h
                (fun e he => by simp at he; subst he; exact ⟨hr1, hr2, hr3⟩)
                (fun d hd => (hhor1_v d hd).2.2.2) hhor1_all
              obtain ⟨rlist₂, hsnd₂, hnd₂, hv₂, hall₂⟩ := MixedHub43.fold_transfer hT₁ hσ₁
                (by decide : ∀ e ∈ [(10, 12), (14, 16), (18, 20)], 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 ∧ anc e.1 = anc e.2)
                hnd₁ (fun t ht => let hv := hv₁ t ht; ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2⟩)
                hall₁ (by simpa [hsnd₁] using hr_f) (by decide) H.no4
              obtain ⟨-, g, -, hEr, hE, hCl, hfar, hsurj⟩ := TreeChart.exists_labels hc hT₂
                (n := 41) (near := []) (hor := [r.2]) (rlist := rlist₂)
                (fun l hl1 hl2 => by simp [excessOf]; exact cub3 (le_of_eq (hT₂.dists_three hl1 hl2).1))
                (List.nodup_singleton _) (fun e he => by simp at he; subst he; exact ⟨hr1, hr2, hr3⟩)
                hhor2_adj hhor2_all hnd₂ hv₂ (fun r' dr' => nbrAt_le_two_of_tree hc hT₂ H.no4 H.no8 dr') hall₂
                (by rw [show rlist₂.length = 3 by rw [← List.length_map Prod.snd, hsnd₂]; decide, hsnd₂]; exact hrn)
              rw [hsnd₂] at hEr hE hCl
              obtain ⟨ph, hph1, hph2, hgph, -⟩ := hsurj h hxh
              obtain ⟨pk, hpk1, hpk2, hgpk, -⟩ := hsurj k hxk
              have hph_m : ph ∈ allRim 41 := List.mem_map.mpr ⟨ph - 22, List.mem_range.mpr (by omega), by omega⟩
              have hpk_m : pk ∈ allRim 41 := List.mem_map.mpr ⟨pk - 22, List.mem_range.mpr (by omega), by omega⟩
              exact H.false_of_chart_labels_init0 g hEr hE hCl hfar hph2 hpk2 hgph hgpk
                (refuted_1h3f_111 r.2 hr_mem ph pk hph_m hpk_m)
          · -- **Subcase `1h3f (2+1+0)`**
            have hcode := lookupT0_f210_ok i (List.mem_range.mpr (by omega)) j (List.mem_range.mpr (by omega))
              k' (List.mem_range.mpr hk12) hij hjk
              (by rw [hgi, hgj, hgk]; simpa using hnd_f)
              (by rw [hgi, hgj, hgk]; simpa using hfc_le 1)
              (by rw [hgi, hgj, hgk]; simpa using hfc_le 2)
              (by rw [hgi, hgj, hgk]; simpa using hfc_le 3)
              (by rw [hgi, hgj, hgk]; exact h111)
            rw [hgi, hgj, hgk] at hcode
            set c₀ := lookupT0_f210 i j k'
            have hσ₀ := isAut_fullAut c₀
            have hT₁ := hT₀.comp hσ₀
            obtain ⟨rlist₁, hsnd₁, hnd₁, hv₁, hall₁⟩ := MixedHub43.fold_transfer hT₀ hσ₀
              (by decide : ∀ e ∈ [(10, 12), (18, 20), (18, 21)], 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 ∧ anc e.1 = anc e.2)
              hr_nd (fun t ht => let hv := hr_v t ht; ⟨hv.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2⟩)
              hr_all (by simpa using hcode) (by decide) H.no4
            obtain ⟨hor₁, -, hhor1_nd, hhor1_len, hhor1_v, hhor1_all⟩ := MixedHub43.horiz_extract_tree hc hT₁
            have h1h₁ : hor₁.length = 1 := by omega
            match hhl : hor₁, h1h₁ with
            | [e₁], _ =>
              have he₁ := hhor1_v e₁ (by simp)
              have hnoac : e₁ ∈ allHorNoAC := by
                have hr1_len : rlist₁.length = 3 := by rw [← List.length_map Prod.snd, hsnd₁]; decide
                match hrl1 : rlist₁, hr1_len with
                | [s₁, s₂, s₃], _ =>
                  have hmap_eq : [s₁.2, s₂.2, s₃.2] = [(10, 12), (18, 20), (18, 21)] := by simpa [hrl1] using hsnd₁
                  simp only [List.cons.injEq] at hmap_eq
                  have vs1 := hv₁ s₁ (by simp); have vs2 := hv₁ s₂ (by simp)
                  have hnoA : ¬(e₁.1 < 14 ∧ e₁.2 < 14) := by
                    rintro ⟨ha1, ha2⟩
                    have h1' : anc e₁.1 = 1 := by
                      have : ∀ u ∈ TreeChart.parents, u < 14 → anc u = 1 := by decide
                      exact this e₁.1 (TreeChart.mem_parents_iff.mpr ⟨he₁.1, by omega⟩) ha1
                    have h2' : anc e₁.2 = 1 := by
                      have : ∀ u ∈ TreeChart.parents, u < 14 → anc u = 1 := by decide
                      exact this e₁.2 (TreeChart.mem_parents_iff.mpr ⟨by omega, he₁.2.2.1⟩) ha2
                    have hs1a : anc s₁.2.1 = 1 := by rw [hmap_eq.1]; decide
                    exact H.no_l3_edge_in_fold_branch_t0 hT₁ hxh hxk b2 hb3_0 vs1.1 vs1.2.1 vs1.2.2.1 vs1.2.2.2.1
                      vs1.2.2.2.2.2.1 vs1.2.2.2.2.2.2 he₁.1 he₁.2.1 he₁.2.2.1 (h1'.trans hs1a.symm) (h2'.trans hs1a.symm) he₁.2.2.2
                  have hnoC : ¬(18 ≤ e₁.1) := by
                    intro hc1
                    have h1' : anc e₁.1 = 3 := by
                      have : ∀ u ∈ TreeChart.parents, 18 ≤ u → anc u = 3 := by decide
                      exact this e₁.1 (TreeChart.mem_parents_iff.mpr ⟨he₁.1, by omega⟩) hc1
                    have h2' : anc e₁.2 = 3 := by
                      have : ∀ u ∈ TreeChart.parents, 18 ≤ u → anc u = 3 := by decide
                      exact this e₁.2 (TreeChart.mem_parents_iff.mpr ⟨by omega, he₁.2.2.1⟩) (by omega)
                    have hs2a : anc s₂.2.1 = 3 := by rw [hmap_eq.2.1]; decide
                    exact H.no_l3_edge_in_fold_branch_t0 hT₁ hxh hxk b2 hb3_0 vs2.1 vs2.2.1 vs2.2.2.1 vs2.2.2.2.1
                      vs2.2.2.2.2.2.1 vs2.2.2.2.2.2.2 he₁.1 he₁.2.1 he₁.2.2.1 (h1'.trans hs2a.symm) (h2'.trans hs2a.symm) he₁.2.2.2
                  have hfin : ∀ a ∈ TreeChart.parents, ∀ b ∈ TreeChart.parents, a < b →
                      ¬(a < 14 ∧ b < 14) → ¬(18 ≤ a) → (a, b) ∈ allHorNoAC := by decide +kernel
                  exact hfin e₁.1 (TreeChart.mem_parents_iff.mpr ⟨he₁.1, by omega⟩)
                    e₁.2 (TreeChart.mem_parents_iff.mpr ⟨by omega, he₁.2.2.1⟩) he₁.2.1 hnoA hnoC
              have hfeas₁ : isFeas [] [e₁] [(10, 12), (18, 20), (18, 21)] = true := by
                have hf := MixedHub43.isFeas_of_tree hT₁ (near := []) (hor := [e₁]) (rlist := rlist₁)
                  (fun l hl1 hl2 => by simp [excessOf]; exact cub3 (le_of_eq (hT₁.dists_three hl1 hl2).1))
                  hhor1_nd hhor1_v hnd₁
                  (fun t ht => let hv := hv₁ t ht; ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2⟩)
                rwa [hsnd₁] at hf
              have hok := lookupT0_210_ok e₁ hnoac hfeas₁
              set r := lookupT0_210 e₁.1 e₁.2
              obtain ⟨hr_mem, hr_f, hr_e⟩ := hok
              obtain ⟨hr1, hr2, hr3, hrn⟩ := orbits210_spec r.2 hr_mem
              have hσ₁ := isAut_fullAut r.1
              have hT₂ := hT₁.comp hσ₁
              have hmap_h : mapsEdgeSet (fullAut r.1) [r.2] [e₁] = true := by simp [mapsEdgeSet, hr_e]
              obtain ⟨hhor2_adj, hhor2_all⟩ := MixedHub43.horiz_transfer hT₁ hσ₁ hmap_h
                (fun e he => by simp at he; subst he; exact ⟨hr1, hr2, hr3⟩)
                (fun d hd => (hhor1_v d hd).2.2.2) hhor1_all
              obtain ⟨rlist₂, hsnd₂, hnd₂, hv₂, hall₂⟩ := MixedHub43.fold_transfer hT₁ hσ₁
                (by decide : ∀ e ∈ [(10, 12), (18, 20), (18, 21)], 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 ∧ anc e.1 = anc e.2)
                hnd₁ (fun t ht => let hv := hv₁ t ht; ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2⟩)
                hall₁ (by simpa [hsnd₁] using hr_f) (by decide) H.no4
              -- Both `h` and `k` are at distance 3 from `(f₁ ∘ fullAut r.1) 3` (two folds in branch 3)!
              have hbr3_hk : G.dist (((f₀ ∘ fullAut c₀) ∘ fullAut r.1) 3) h = 3 ∧
                  G.dist (((f₀ ∘ fullAut c₀) ∘ fullAut r.1) 3) k = 3 := by
                have hr2_len : rlist₂.length = 3 := by rw [← List.length_map Prod.snd, hsnd₂]; decide
                match hrl2 : rlist₂, hr2_len with
                | [s₁, s₂, s₃], _ =>
                  have hmap_eq : [s₁.2, s₂.2, s₃.2] = [(10, 12), (18, 20), (18, 21)] := by simpa [hrl2] using hsnd₂
                  simp only [List.cons.injEq] at hmap_eq
                  have vs2 := hv₂ s₂ (by simp); have vs3 := hv₂ s₃ (by simp)
                  have hnd2' : [s₁.1, s₂.1, s₃.1].Nodup := by simpa [hrl2] using hnd₂
                  have hs23_ne : s₂.1 ≠ s₃.1 := by
                    have := (List.nodup_cons.mp (List.nodup_cons.mp hnd2').2).1; exact fun e => this (by simp [e])
                  have ha2 : anc s₂.2.1 = 3 := by rw [hmap_eq.2.1]; decide
                  have ha3 : anc s₃.2.1 = 3 := by rw [hmap_eq.2.2.1]; decide
                  have h3 := H.two_folds_force_t3_t0 hT₂ hxh hxk b2 hb3_0 vs2.1 vs3.1 hs23_ne
                    vs2.2.1 vs2.2.2.1 vs2.2.2.2.1 vs3.2.1 vs3.2.2.1 vs3.2.2.2.1 (ha2.trans ha3.symm)
                    vs2.2.2.2.2.2.1 vs2.2.2.2.2.2.2 vs3.2.2.2.2.2.1 vs3.2.2.2.2.2.2
                  rwa [ha2] at h3
              obtain ⟨-, g, -, hEr, hE, hCl, hfar, hsurj⟩ := TreeChart.exists_labels hc hT₂
                (n := 41) (near := []) (hor := [r.2]) (rlist := rlist₂)
                (fun l hl1 hl2 => by simp [excessOf]; exact cub3 (le_of_eq (hT₂.dists_three hl1 hl2).1))
                (List.nodup_singleton _) (fun e he => by simp at he; subst he; exact ⟨hr1, hr2, hr3⟩)
                hhor2_adj hhor2_all hnd₂ hv₂ (fun r' dr' => nbrAt_le_two_of_tree hc hT₂ H.no4 H.no8 dr') hall₂
                (by rw [show rlist₂.length = 3 by rw [← List.length_map Prod.snd, hsnd₂]; decide, hsnd₂]; exact hrn)
              rw [hsnd₂] at hEr hE hCl hsurj
              have inBr3 : ∀ w, G.dist x w = 4 → G.dist (((f₀ ∘ fullAut c₀) ∘ fullAut r.1) 3) w = 3 →
                  ∃ q, 22 ≤ q ∧ q < 41 ∧ g q = w ∧ q ∈ branchRim 41 [] [r.2] [(10, 12), (18, 20), (18, 21)] 3 := by
                intro w dw d3
                obtain ⟨q, hq1, hq2, hgq, hbr⟩ := hsurj w dw
                have df3 : G.dist x (((f₀ ∘ fullAut c₀) ∘ fullAut r.1) 3) = 1 := by rw [hT₂.dist 3 (by decide)]; decide
                obtain ⟨p, l, h3p, hpl, hlw, dp, dl⟩ := dist_three_step_layer4 hc df3 dw d3
                obtain ⟨ll, hll1, hll2, rfl⟩ := hT₂.cover₃ hc dl
                have hpll : p = ((f₀ ∘ fullAut c₀) ∘ fullAut r.1) (par ll) := hT₂.up ll hll1 hll2 p hpl.symm dp
                have hanc3 : anc ll = 3 := by
                  obtain ⟨j, hj, hmj, heq⟩ := hT₂.nbr (par ll) (par_lt_ten ll hll2) _ (hpll ▸ h3p.symm)
                  have ej : j = 3 := hT₂.inj j hj 3 (by decide) heq.symm; rw [ej] at hmj
                  rcases hmj with ⟨h', -⟩ | ⟨h', -⟩
                  · rw [par_par_eq_anc ll hll2 hll1] at h'; exact h'.symm
                  · have hp4 := (anc_of_three ll hll2 hll1).2.2.2.1
                    have hp3 : par 3 = 0 := by decide
                    omega
                have hq_br : rimBranch [] [r.2] [(10, 12), (18, 20), (18, 21)] q = 3 := (hbr ll hll1 hll2 hlw).trans hanc3
                exact ⟨q, hq1, hq2, hgq, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨q - 22, List.mem_range.mpr (by omega), by omega⟩, decide_eq_true hq_br⟩⟩
              obtain ⟨ph, _, hph2, hgph, hph_m⟩ := inBr3 h hxh hbr3_hk.1
              obtain ⟨pk, _, hpk2, hgpk, hpk_m⟩ := inBr3 k hxk hbr3_hk.2
              exact H.false_of_chart_labels_init0 g hEr hE hCl hfar hph2 hpk2 hgph hgpk
                (refuted_1h3f_210 r.2 hr_mem ph pk hph_m hpk_m)
      · -- **Subcase `(2, 1)`:** normalize fold to `(18, 20)`, both edges outside branch `3` → `lookupT0_2h1f`!
        have h2h : hor₀.length = 2 := by omega
        have hr1 : rlist₀.length = 1 := by omega
        match hrl : rlist₀, hr1 with
        | [t₀], _ =>
          have hv0 := hr_v t₀ (by simp)
          set c₀ := normFoldCode t₀.2.1 t₀.2.2
          have hσ₀ := isAut_fullAut c₀
          have hT₁ := hT₀.comp hσ₀
          have hfold_map : mapsEdgeSet (fullAut c₀) [(18, 20)] [t₀.2] = true := by
            have := normFoldCode_ok t₀.2 hv0.2.1; simpa [mapsEdgeSet, c₀] using this
          obtain ⟨rlist₁, hsnd₁, hnd₁, hv₁, hall₁⟩ := MixedHub43.fold_transfer hT₀ hσ₀
            (by decide : ∀ e ∈ [(18, 20)], 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 ∧ anc e.1 = anc e.2)
            hr_nd (fun t ht => let hv := hr_v t ht; ⟨hv.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2⟩)
            hr_all (by simpa using hfold_map) (by decide) H.no4
          obtain ⟨hor₁, hhor1_sub, hhor1_nd, hhor1_len, hhor1_v, hhor1_all⟩ := MixedHub43.horiz_extract_tree hc hT₁
          have h2h₁ : hor₁.length = 2 := by omega
          match hhl : hor₁, h2h₁ with
          | [e₁, e₂], _ =>
            have hin_noc : ∀ e ∈ ([e₁, e₂] : List (ℕ × ℕ)), e ∈ allHorNoC := by
              intro e he
              have hv := hhor1_v e he
              have hnoC : ¬(18 ≤ e.1) := by
                intro hc1
                have hr1_len : rlist₁.length = 1 := by rw [← List.length_map Prod.snd, hsnd₁]; decide
                match hrl1 : rlist₁, hr1_len with
                | [s₁], _ =>
                  have hs1_snd : s₁.2 = (18, 20) := by
                    have : [s₁.2] = [(18, 20)] := by simpa [hrl1] using hsnd₁
                    exact (List.cons.inj this).1
                  have hvs := hv₁ s₁ (by simp)
                  have h1' : anc e.1 = 3 := by
                    have : ∀ u ∈ TreeChart.parents, 18 ≤ u → anc u = 3 := by decide
                    exact this e.1 (TreeChart.mem_parents_iff.mpr ⟨hv.1, by omega⟩) hc1
                  have h2' : anc e.2 = 3 := by
                    have : ∀ u ∈ TreeChart.parents, 18 ≤ u → anc u = 3 := by decide
                    exact this e.2 (TreeChart.mem_parents_iff.mpr ⟨by omega, hv.2.2.1⟩) (by omega)
                  have hsa : anc s₁.2.1 = 3 := by rw [hs1_snd]; decide
                  exact H.no_l3_edge_in_fold_branch_t0 hT₁ hxh hxk b2 hb3_0 hvs.1 hvs.2.1 hvs.2.2.1 hvs.2.2.2.1
                    hvs.2.2.2.2.2.1 hvs.2.2.2.2.2.2 hv.1 hv.2.1 hv.2.2.1 (h1'.trans hsa.symm) (h2'.trans hsa.symm) hv.2.2.2
              have hfin : ∀ a ∈ TreeChart.parents, ∀ b ∈ TreeChart.parents, a < b → ¬(18 ≤ a) → (a, b) ∈ allHorNoC := by decide +kernel
              exact hfin e.1 (TreeChart.mem_parents_iff.mpr ⟨hv.1, by omega⟩)
                e.2 (TreeChart.mem_parents_iff.mpr ⟨by omega, hv.2.2.1⟩) hv.2.1 hnoC
            -- Since `allHorNoC = allTreePairs.filter ...`, `[e₁, e₂]` is a sublist of `allHorNoC`!
            have hsub_noc : ([e₁, e₂] : List (ℕ × ℕ)).Sublist allHorNoC := by
              have htp_eq : MixedHub43.allTreePairs = allTreePairs := by decide
              have hsub' : ([e₁, e₂] : List (ℕ × ℕ)).Sublist allTreePairs := by rwa [← htp_eq]
              have hfilt : ([e₁, e₂].filter fun e => !(18 ≤ e.1)) = [e₁, e₂] := by
                have m1 := hin_noc e₁ (by simp); have m2 := hin_noc e₂ (by simp)
                simp only [allHorNoC, List.mem_filter] at m1 m2
                simp [m1.2, m2.2]
              rw [← hfilt]; exact hsub'.filter _
            have m1 := hin_noc e₁ (by simp); have m2 := hin_noc e₂ (by simp)
            have hij := sublist_idx_lt allHorNoC_nodup hsub_noc
            have hj60 : allHorNoC.idxOf e₂ < 60 := allHorNoC_len ▸ List.idxOf_lt_length_of_mem m2
            set i := allHorNoC.idxOf e₁; set j := allHorNoC.idxOf e₂
            have hget : ∀ e ∈ allHorNoC, allHorNoC.getD (allHorNoC.idxOf e) (10, 11) = e := fun e he => by
              rw [List.getD_eq_getElem?_getD, List.getElem?_idxOf he]; rfl
            have hgi := hget e₁ m1; have hgj := hget e₂ m2
            have hfeas₁ : isFeas [] [e₁, e₂] [(18, 20)] = true := by
              have hf := MixedHub43.isFeas_of_tree hT₁ (near := []) (hor := [e₁, e₂]) (rlist := rlist₁)
                (fun l hl1 hl2 => by simp [excessOf]; exact cub3 (le_of_eq (hT₁.dists_three hl1 hl2).1))
                hhor1_nd hhor1_v hnd₁
                (fun t ht => let hv := hv₁ t ht; ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2⟩)
              rwa [hsnd₁] at hf
            have hok := lookupT0_2h1f_ok i j (by omega) hj60 hij (by rw [hgi, hgj]; exact hfeas₁)
            rw [hgi, hgj] at hok
            set r := lookupT0_2h1f i j
            obtain ⟨hr_mem, hr_f, hr_h⟩ := hok
            obtain ⟨hsh_nd, hsh_v, hsn⟩ := orbits2h1f_spec r.2 hr_mem
            have hσ₁ := isAut_fullAut r.1
            have hT₂ := hT₁.comp hσ₁
            obtain ⟨hhor2_adj, hhor2_all⟩ := MixedHub43.horiz_transfer hT₁ hσ₁ hr_h hsh_v
              (fun d hd => (hhor1_v d hd).2.2.2) hhor1_all
            obtain ⟨rlist₂, hsnd₂, hnd₂, hv₂, hall₂⟩ := MixedHub43.fold_transfer hT₁ hσ₁
              (by decide : ∀ e ∈ [(18, 20)], 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 ∧ anc e.1 = anc e.2)
              hnd₁ (fun t ht => let hv := hv₁ t ht; ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2⟩)
              hall₁ (by simp [mapsEdgeSet, hsnd₁, hr_f]) (by decide) H.no4
            obtain ⟨-, g, -, hEr, hE, hCl, hfar, hsurj⟩ := TreeChart.exists_labels hc hT₂
              (n := 41) (near := []) (hor := r.2) (rlist := rlist₂)
              (fun l hl1 hl2 => by simp [excessOf]; exact cub3 (le_of_eq (hT₂.dists_three hl1 hl2).1))
              hsh_nd hsh_v hhor2_adj hhor2_all hnd₂ hv₂
              (fun r' dr' => nbrAt_le_two_of_tree hc hT₂ H.no4 H.no8 dr') hall₂
              (by rw [show rlist₂.length = 1 by rw [← List.length_map Prod.snd, hsnd₂]; decide, hsnd₂]; exact hsn)
            rw [hsnd₂] at hEr hE hCl
            obtain ⟨ph, hph1, hph2, hgph, -⟩ := hsurj h hxh
            obtain ⟨pk, hpk1, hpk2, hgpk, -⟩ := hsurj k hxk
            have hph_m : ph ∈ allRim 41 := List.mem_map.mpr ⟨ph - 22, List.mem_range.mpr (by omega), by omega⟩
            have hpk_m : pk ∈ allRim 41 := List.mem_map.mpr ⟨pk - 22, List.mem_range.mpr (by omega), by omega⟩
            exact H.false_of_chart_labels_init0 g hEr hE hCl hfar hph2 hpk2 hgph hgpk
              (refuted_2h1f r.2 hr_mem ph pk hph_m hpk_m)

end Hyp

end MathProofs.ErdosGyarfas.DiameterFour.MixedHub41
