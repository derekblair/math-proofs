import MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.Basic
import MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.NormalizeT0

/-!
# Mixed hubs at order 43: Step 1 (`t = 0`)

No W-root `x` can lie at distance `4` from both hubs `h` and `k` (`Hyp.no_t0`).
At such an `x`, the deficit equation gives `horiz₁ = horiz₂ = b₂ = b₃ = 0` and `horiz₃ + b₄ = 3`:
* **`0h3f`** (`horiz₃ = 0, b₄ = 3`): if all three branches contain a fold, each branch root
  `f 1, f 2, f 3 ∈ W` has `t ≥ 1` (`c6_fold_forces_t_pos`), so two distinct branches must see the
  same rim hub at distance `3`, closing a `C₈` (`no_both_see_rim_tree`). Otherwise at most two
  branches carry folds, normalizing to `3` hub-independent orbits (`CertsT0.refuted_0h3f`).
* **`1h1f`** (`horiz₃ = 2, b₄ = 1`): normalizing the fold to `(18, 20)` yields `8` universal
  orbits (`CertsT0.refuted_1h1f_all`) plus the single orbit `e = (10, 14), f = (18, 20)`. In that
  orbit the branch-`3` fold forces a hub in branch `3`; swapping branches `1 ↔ 2` if needed puts
  both hubs in `rimBC_10_14` (`CertsT0.refuted_1h1f_10_14`).
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub43

open SimpleGraph Finset RootedTree TreeChart Defs CertsT0 NormalizeT0

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Closed-form `fullAut` code sending `(18, 20)` to any valid rim fold `(u, v)`. -/
private def normFoldCode (u v : ℕ) : ℕ :=
  let b := (u - 10) / 4
  let p := match b with | 0 => 3 | 1 => 2 | _ => 0
  let bits := (((u - 10) % 2) <<< 7) ||| (((v - 10) % 2) <<< 8)
  512 * p + bits

private theorem normFoldCode_ok : ∀ e ∈ validFolds,
    normEdge (fullAut (normFoldCode e.1 e.2)) (18, 20) = e := by decide +kernel

private theorem orbits0h3f_spec : ∀ fs ∈ orbits0h3f,
    fs.Nodup ∧ (∀ e ∈ fs, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 ∧ anc e.1 = anc e.2) ∧
    22 + fs.length + (TreeChart.freshSlots [] [] fs).length = 43 := by decide +kernel

private theorem orbits1h1fAll_spec : ∀ e ∈ orbits1h1fAll,
    10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 ∧
    22 + 1 + (TreeChart.freshSlots [] [e] [(18, 20)]).length = 43 := by decide +kernel

private theorem sublist_idx_three {α : Type*} [DecidableEq α] {xs : List α} (hnd : xs.Nodup)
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

/-- **Step 1 (`t = 0`).** Every W-root `x` sees at least one hub at distance `3`. -/
theorem no_t0 {x : V} (hx : 3 ≤ G.dist h x) (hx' : 3 ≤ G.dist k x) :
    1 ≤ ∑ u ∈ layer G x 3, (G.degree u - 3) := by
  by_contra hlt
  have ht0 : ∑ u ∈ layer G x 3, (G.degree u - 3) = 0 := by omega
  have hc := H.conn
  have hid := H.identity hx hx'
  rw [ht0, add_zero] at hid
  obtain ⟨m2, hm2⟩ := even_horiz (G := G) x 2
  have h1 : horiz G x 1 = 0 := by omega
  have h2 : horiz G x 2 = 0 := by omega
  have b2 : surplus G x 2 = 0 := by omega
  have b3 : surplus G x 3 = 0 := by omega
  rw [H.excess_eq x] at ht0
  have hxh : G.dist x h = 4 := by
    have le4 := H.diam.2 x h
    have ne3 : G.dist x h ≠ 3 := by intro e; simp [e] at ht0
    rw [SimpleGraph.dist_comm] at hx; omega
  have hxk : G.dist x k = 4 := by
    have le4 := H.diam.2 x k
    have ne3 : G.dist x k ≠ 3 := by intro e; simp [e] at ht0
    rw [SimpleGraph.dist_comm] at hx'; omega
  have cub3 : ∀ {v}, G.dist x v ≤ 3 → G.degree v = 3 := fun {v} dv =>
    H.cubic v (fun e => by subst e; omega) (fun e => by subst e; omega)
  have cub2 : ∀ {v}, G.dist x v ≤ 2 → G.degree v = 3 := fun dv => cub3 (by omega)
  obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc', -⟩ :=
    exists_three_nbrs (cub2 (by rw [SimpleGraph.dist_self]; omega))
  obtain ⟨f₀, hT₀, -, -, -⟩ := exists_isTree hc cub2 h1 h2 b2 b3 ha hb hc' hab hac hbc
  obtain ⟨hor₀, -, hhor_nd, hhor_len, hhor_v, hhor_all⟩ := horiz_extract_tree hc hT₀
  obtain ⟨rlist₀, hr_sub, hr_nd, hr_len, hr_v, hr_all⟩ := fold_extract_tree hc hT₀ H.no4 H.no8
  -- `2 * hor₀.length + rlist₀.length = 3`, so either `(0, 3)` or `(1, 1)`.
  have hsum3 : 2 * hor₀.length + rlist₀.length = 3 := by omega
  by_cases h0h : hor₀.length = 0
  · -- **Subcase 1: `0h3f` (three rim folds, zero horizontal edges).**
    have hhor_nil : hor₀ = [] := List.eq_nil_of_length_eq_zero h0h
    have hr3 : rlist₀.length = 3 := by omega
    match hrl : rlist₀, hr3 with
    | [t₁, t₂, t₃], _ =>
      have hv1 := hr_v t₁ (by simp)
      have hv2 := hr_v t₂ (by simp)
      have hv3 := hr_v t₃ (by simp)
      by_cases hall3 : notAllThreeBranches t₁.2 t₂.2 t₃.2 = true
      · -- At most two branches contain folds: dispatch to `lookup0h3f` + `refuted_0h3f`.
        have hvf_len : validFolds.length = 12 := by decide
        have hsub3 : [t₁.2, t₂.2, t₃.2].Sublist validFolds := by simpa using hr_sub
        obtain ⟨hij, hjk, hk12⟩ := sublist_idx_three validFolds_nodup hsub3
        rw [hvf_len] at hk12
        set i := validFolds.idxOf t₁.2
        set j := validFolds.idxOf t₂.2
        set k' := validFolds.idxOf t₃.2
        have hget : ∀ e ∈ validFolds, validFolds.getD (validFolds.idxOf e) (10, 12) = e := fun e he => by
          rw [List.getD_eq_getElem?_getD, List.getElem?_idxOf he]; rfl
        have hgi : validFolds.getD i (10, 12) = t₁.2 := hget t₁.2 hv1.2.1
        have hgj : validFolds.getD j (10, 12) = t₂.2 := hget t₂.2 hv2.2.1
        have hgk : validFolds.getD k' (10, 12) = t₃.2 := hget t₃.2 hv3.2.1
        have hfeas : isFeas [] [] [t₁.2, t₂.2, t₃.2] = true := by
          have hf := isFeas_of_tree hT₀ (near := []) (hor := []) (rlist := [t₁, t₂, t₃])
            (fun l hl hl' => by simp [excessOf]; exact cub3 (by rw [(hT₀.dists_three hl hl').1]))
            List.nodup_nil (fun _ hm => by cases hm) hr_nd
            (fun t ht => let hv := hr_v t ht; ⟨hv.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2⟩)
          simpa using hf
        have hok := lookup0h3f_ok i (List.mem_range.mpr (by omega))
          j (List.mem_range.mpr (by omega)) k' (List.mem_range.mpr hk12) hij hjk
          (by rw [hgi, hgj, hgk]; exact hall3) (by rw [hgi, hgj, hgk]; exact hfeas)
        rw [hgi, hgj, hgk] at hok
        set r := lookup0h3f i j k'
        obtain ⟨hr_mem, hr_map⟩ := hok
        obtain ⟨hfs_nd, hfs_v, hfs_n⟩ := orbits0h3f_spec r.2 hr_mem
        have hσ := isAut_fullAut r.1
        have hT₁ := hT₀.comp hσ
        obtain ⟨rlist₁, hsnd₁, hnd₁, hv₁, hall₁⟩ := fold_transfer hT₀ hσ hfs_v hr_nd
          (fun t ht => let hv := hr_v t ht; ⟨hv.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2⟩)
          hr_all (by simpa using hr_map) hfs_nd H.no4
        have hno_hor : ∀ a b, 10 ≤ a → a < b → b < 22 → G.Adj ((f₀ ∘ fullAut r.1) a) ((f₀ ∘ fullAut r.1) b) →
            (a, b) ∈ ([] : List (ℕ × ℕ)) := by
          intro a b ha hab hb hadj
          have h3z : horiz G x 3 = 0 := by omega
          exact absurd hadj (not_adj_of_horiz_eq_zero h3z (hT₁.dists_three ha (by omega)).1
            (hT₁.dists_three (by omega) hb).1)
        obtain ⟨-, g, -, hErange, hE, hCl, hfar, hsurj⟩ := TreeChart.exists_labels hc hT₁
          (n := 43) (near := []) (hor := []) (rlist := rlist₁)
          (fun l hl hl' => by simp [excessOf]; exact cub3 (le_of_eq (hT₁.dists_three hl hl').1))
          List.nodup_nil (fun _ hm => by cases hm) (fun _ hm => by cases hm) hno_hor
          hnd₁ hv₁ (fun r' dr' => nbrAt_le_two_of_tree hc hT₁ H.no4 H.no8 dr') hall₁
          (by rw [show rlist₁.length = r.2.length by rw [← List.length_map Prod.snd, hsnd₁], hsnd₁]; exact hfs_n)
        rw [hsnd₁] at hErange hE hCl
        obtain ⟨ph, hph1, hph2, hgph, -⟩ := hsurj h hxh
        obtain ⟨pk, hpk1, hpk2, hgpk, -⟩ := hsurj k hxk
        have hph_m : ph ∈ allRim 43 := List.mem_map.mpr ⟨ph - 22, List.mem_range.mpr (by omega), by omega⟩
        have hpk_m : pk ∈ allRim 43 := List.mem_map.mpr ⟨pk - 22, List.mem_range.mpr (by omega), by omega⟩
        exact H.false_of_chart_labels_init0 g hErange hE hCl hfar hph2 hpk2 hgph hgpk
          (refuted_0h3f r.2 hr_mem ph pk hph_m hpk_m)
      · -- All three branches contain a fold → each branch root `f₀ 1, f₀ 2, f₀ 3` sees `h` or `k`
        -- at distance `3`; by pigeonhole two distinct branches see the same hub (`C₈`).
        have hne_all : anc t₁.2.1 ≠ anc t₂.2.1 ∧ anc t₁.2.1 ≠ anc t₃.2.1 ∧ anc t₂.2.1 ≠ anc t₃.2.1 := by
          unfold notAllThreeBranches at hall3
          have h' : (anc t₁.2.1 ≠ anc t₂.2.1 ∧ anc t₁.2.1 ≠ anc t₃.2.1) ∧ anc t₂.2.1 ≠ anc t₃.2.1 := by
            simpa [Bool.not_eq_true'] using hall3
          exact ⟨h'.1.1, h'.1.2, h'.2⟩
        have ht_pos : ∀ t ∈ ([t₁, t₂, t₃] : List (V × ℕ × ℕ)),
            G.dist (f₀ (anc t.2.1)) h = 3 ∨ G.dist (f₀ (anc t.2.1)) k = 3 := by
          intro t ht
          have hv := hr_v t ht
          have hcf := H.c6_fold_forces_t_pos hT₀ hxh hxk b2 b3 hv.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1
            hv.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2
          have hpos := hcf.2
          rw [H.excess_eq] at hpos
          by_cases hh : G.dist (f₀ (anc t.2.1)) h = 3
          · exact Or.inl hh
          · right; by_contra hk; simp [hh, hk] at hpos
        have hrng : ∀ t ∈ ([t₁, t₂, t₃] : List (V × ℕ × ℕ)), 0 < anc t.2.1 ∧ anc t.2.1 < 4 := fun t ht => by
          have hv := hr_v t ht
          have ha := anc_of_three t.2.1 (by omega) hv.2.2.1
          exact ⟨ha.1, ha.2.1⟩
        have p1 := ht_pos t₁ (by simp); have r1 := hrng t₁ (by simp)
        have p2 := ht_pos t₂ (by simp); have r2 := hrng t₂ (by simp)
        have p3 := ht_pos t₃ (by simp); have r3 := hrng t₃ (by simp)
        rcases p1 with h1' | k1' <;> rcases p2 with h2' | k2'
        · exact H.no_both_see_rim_tree hT₀ b2 b3 r1.1 r1.2 r2.1 r2.2 hne_all.1 hxh h1' h2'
        · rcases p3 with h3' | k3'
          · exact H.no_both_see_rim_tree hT₀ b2 b3 r1.1 r1.2 r3.1 r3.2 hne_all.2.1 hxh h1' h3'
          · exact H.no_both_see_rim_tree hT₀ b2 b3 r2.1 r2.2 r3.1 r3.2 hne_all.2.2 hxk k2' k3'
        · rcases p3 with h3' | k3'
          · exact H.no_both_see_rim_tree hT₀ b2 b3 r2.1 r2.2 r3.1 r3.2 hne_all.2.2 hxh h2' h3'
          · exact H.no_both_see_rim_tree hT₀ b2 b3 r1.1 r1.2 r3.1 r3.2 hne_all.2.1 hxk k1' k3'
        · exact H.no_both_see_rim_tree hT₀ b2 b3 r1.1 r1.2 r2.1 r2.2 hne_all.1 hxk k1' k2'
  · -- **Subcase 2: `1h1f` (one horizontal edge, one rim fold).**
    have h1h : hor₀.length = 1 := by omega
    have hr1 : rlist₀.length = 1 := by omega
    match hrl : rlist₀, hr1 with
    | [t₀], _ =>
      have hv0 := hr_v t₀ (by simp)
      -- First normalize the fold `t₀.2` to `(18, 20)`.
      set c₀ := normFoldCode t₀.2.1 t₀.2.2
      have hσ₀ := isAut_fullAut c₀
      have hT₁ := hT₀.comp hσ₀
      have hfold_map : mapsEdgeSet (fullAut c₀) [(18, 20)] [t₀.2] = true := by
        have := normFoldCode_ok t₀.2 hv0.2.1
        simpa [mapsEdgeSet, c₀] using this
      obtain ⟨rlist₁, hsnd₁, hnd₁, hv₁, hall₁⟩ := fold_transfer hT₀ hσ₀
        (by decide : ∀ e ∈ [(18, 20)], 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 ∧ anc e.1 = anc e.2)
        hr_nd (fun t ht => let hv := hr_v t ht; ⟨hv.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2⟩)
        hr_all (by simpa using hfold_map) (by decide) H.no4
      -- Extract the unique horizontal edge `(a₁, b₁)` in `f₁ := f₀ ∘ fullAut c₀`.
      obtain ⟨hor₁, -, hhor1_nd, hhor1_len, hhor1_v, hhor1_all⟩ := horiz_extract_tree hc hT₁
      have h1h₁ : hor₁.length = 1 := by omega
      match hhl : hor₁, h1h₁ with
      | [(a₁, b₁)], _ =>
        have he₁ := hhor1_v (a₁, b₁) (by simp)
        have hfeas₁ : isFeas [] [(a₁, b₁)] [(18, 20)] = true := by
          have hf := isFeas_of_tree hT₁ (near := []) (hor := [(a₁, b₁)]) (rlist := rlist₁)
            (fun l hl hl' => by simp [excessOf]; exact cub3 (le_of_eq (hT₁.dists_three hl hl').1))
            hhor1_nd hhor1_v hnd₁
            (fun t ht => let hv := hv₁ t ht; ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2⟩)
          rwa [hsnd₁] at hf
        have hok := lookup1h1f_ok a₁ (TreeChart.mem_parents_iff.mpr ⟨he₁.1, by omega⟩)
          b₁ (TreeChart.mem_parents_iff.mpr ⟨by omega, he₁.2.2.1⟩) he₁.2.1 hfeas₁
        set r := lookup1h1f a₁ b₁
        obtain ⟨hrep, hfix_f, hmap_e⟩ := hok
        have hσ₁ := isAut_fullAut r.1
        have hT₂ := hT₁.comp hσ₁
        have hmap_h : mapsEdgeSet (fullAut r.1) [r.2] [(a₁, b₁)] = true := by
          simp [mapsEdgeSet, hmap_e]
        have hmap_f : mapsEdgeSet (fullAut r.1) [(18, 20)] [(18, 20)] = true := by
          simp [mapsEdgeSet, hfix_f]
        rcases hrep with h1014 | hall_orb
        · -- Special orbit `r.2 = (10, 14)`, fold `(18, 20)`:
          rw [h1014] at hmap_h
          obtain ⟨hhor2_adj, hhor2_all⟩ := horiz_transfer hT₁ hσ₁ hmap_h
            (by decide : ∀ e ∈ [(10, 14)], 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22)
            (fun d hd => by simp at hd; subst hd; exact he₁.2.2.2) hhor1_all
          obtain ⟨rlist₂, hsnd₂, hnd₂, hv₂, hall₂⟩ := fold_transfer hT₁ hσ₁
            (by decide : ∀ e ∈ [(18, 20)], 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 ∧ anc e.1 = anc e.2)
            hnd₁ (fun t ht => let hv := hv₁ t ht; ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2⟩)
            hall₁ (by rw [hsnd₁]; exact hmap_f) (by decide) H.no4
          -- Helper: refute any tree `f` with hor `[(10, 14)]`, fold `[(18, 20)]` where both `h` and `k`
          -- have `rimBranch ∈ {2, 3}`!
          have refute_bc : ∀ (f : ℕ → V) (hT : IsTree G x f)
              (hha : ∀ e ∈ [(10, 14)], G.Adj (f e.1) (f e.2))
              (hhall : ∀ a b, 10 ≤ a → a < b → b < 22 → G.Adj (f a) (f b) → (a, b) ∈ [(10, 14)])
              (rl : List (V × ℕ × ℕ)) (hsnd : rl.map Prod.snd = [(18, 20)])
              (hnd : (rl.map Prod.fst).Nodup)
              (hv : ∀ t ∈ rl, G.dist x t.1 = 4 ∧ 10 ≤ t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 22 ∧
                anc t.2.1 = anc t.2.2 ∧ G.Adj t.1 (f t.2.1) ∧ G.Adj t.1 (f t.2.2))
              (hall : ∀ r', G.dist x r' = 4 → 2 ≤ nbrAt G x r' 3 → r' ∈ rl.map Prod.fst)
              (nh : ∀ l, 10 ≤ l → l < 22 → anc l = 1 → ¬G.Adj (f l) h)
              (nk : ∀ l, 10 ≤ l → l < 22 → anc l = 1 → ¬G.Adj (f l) k), False := by
            intro f hT hha hhall rl hsnd hnd hv hall nh nk
            obtain ⟨-, g, -, hErange, hE, hCl, hfar, hsurj⟩ := TreeChart.exists_labels hc hT
              (n := 43) (near := []) (hor := [(10, 14)]) (rlist := rl)
              (fun l hl hl' => by simp [excessOf]; exact cub3 (by rw [(hT.dists_three hl hl').1]))
              (by decide) (by decide) hha hhall hnd hv
              (fun r' dr' => nbrAt_le_two_of_tree hc hT H.no4 H.no8 dr') hall
              (by rw [show rl.length = 1 by rw [← List.length_map Prod.snd, hsnd]; rfl, hsnd]; decide)
            rw [hsnd] at hErange hE hCl hsurj
            have mem_bc : ∀ w, G.dist x w = 4 →
                (∀ l, 10 ≤ l → l < 22 → anc l = 1 → ¬G.Adj (f l) w) →
                ∃ p, p < 43 ∧ g p = w ∧ p ∈ rimBC_10_14 := by
              intro w dw hno1
              obtain ⟨p, hp1, hp2, hgp, hbr⟩ := hsurj w dw
              obtain ⟨q, hqw, hq⟩ := exists_parent hc x (by omega : 0 < G.dist x w)
              obtain ⟨l, hl1, hl2, rfl⟩ := hT.cover₃ hc (by omega : G.dist x q = 3)
              have hbr_eq := hbr l hl1 hl2 hqw
              have hne1 : anc l ≠ 1 := fun e => hno1 l hl1 hl2 e hqw
              have ha_rng := anc_of_three l hl2 hl1
              have hp_rim : p ∈ allRim 43 :=
                List.mem_map.mpr ⟨p - 22, List.mem_range.mpr (by omega), by omega⟩
              have h23 : rimBranch [] [(10, 14)] [(18, 20)] p = 2 ∨
                  rimBranch [] [(10, 14)] [(18, 20)] p = 3 := by omega
              refine ⟨p, hp2, hgp, ?_⟩
              unfold rimBC_10_14 branchRim
              rw [List.mem_append, List.mem_filter, List.mem_filter]
              rcases h23 with h2' | h3'
              · exact Or.inl ⟨hp_rim, decide_eq_true h2'⟩
              · exact Or.inr ⟨hp_rim, decide_eq_true h3'⟩
            obtain ⟨ph, hph2, hgph, hph_m⟩ := mem_bc h hxh nh
            obtain ⟨pk, hpk2, hgpk, hpk_m⟩ := mem_bc k hxk nk
            exact H.false_of_chart_labels_init0 g hErange hE hCl hfar hph2 hpk2 hgph hgpk
              (refuted_1h1f_10_14 ph pk hph_m hpk_m)
          -- Branch 3 has fold `(18, 20)` in `f₂ := (f₀ ∘ fullAut c₀) ∘ fullAut r.1`:
          set f₂ := (f₀ ∘ fullAut c₀) ∘ fullAut r.1
          have hrl2_len : rlist₂.length = 1 := by rw [← List.length_map Prod.snd, hsnd₂]; rfl
          obtain ⟨tf, htf_eq⟩ : ∃ tf, rlist₂ = [tf] := by
            match rlist₂, hrl2_len with | [tf], _ => exact ⟨tf, rfl⟩
          have htf_pair : tf.2 = (18, 20) := by
            have := congrArg List.head? hsnd₂; simp [htf_eq] at this; exact this
          have htf_v := hv₂ tf (by simp [htf_eq])
          rw [htf_pair] at htf_v
          have hc6 := H.c6_fold_forces_t_pos hT₂ hxh hxk b2 b3 htf_v.1 (by decide) (by decide)
            (by decide) htf_v.2.2.2.2.2.1 htf_v.2.2.2.2.2.2
          have ht3_pos := hc6.2
          rw [H.excess_eq] at ht3_pos
          have hanc18 : anc 18 = 3 := by decide
          rw [hanc18] at ht3_pos
          have hub_in_3 : G.dist (f₂ 3) h = 3 ∨ G.dist (f₂ 3) k = 3 := by
            by_cases hh : G.dist (f₂ 3) h = 3
            · exact Or.inl hh
            · right; by_contra hk; simp [hh, hk] at ht3_pos
          -- Helper: if `G.dist (f₂ 3) w = 3`, then `w` has a parent in branch `3` and none in branch `1` or `2`.
          have in_3_no_12 : ∀ {w : V}, G.dist x w = 4 → G.dist (f₂ 3) w = 3 →
              ∀ l, 10 ≤ l → l < 22 → anc l ≠ 3 → ¬G.Adj (f₂ l) w := by
            intro w dw d3w l hl1 hl2 hne hadj
            have df3 : G.dist x (f₂ 3) = 1 := by rw [hT₂.dist 3 (by decide)]; decide
            obtain ⟨p, q, h3p, hpq, hqw, dp, dq⟩ := dist_three_step_layer4 hc df3 dw d3w
            obtain ⟨l3, hl3a, hl3b, rfl⟩ := hT₂.cover₃ hc dq
            have hpl3 : p = f₂ (par l3) := hT₂.up l3 hl3a hl3b p hpq.symm dp
            have hanc3 : anc l3 = 3 := by
              have hlt10 : par l3 < 10 := par_lt_ten l3 hl3b
              obtain ⟨j, hj, hmj, heq⟩ := hT₂.nbr (par l3) hlt10 _ (hpl3 ▸ h3p.symm)
              have hj3 : j = 3 := hT₂.inj j hj 3 (by decide) heq.symm
              rw [hj3] at hmj
              rcases hmj with ⟨h, -⟩ | ⟨h, -⟩
              · rw [par_par_eq_anc l3 hl3b hl3a] at h; exact h.symm
              · have hp4 : 4 ≤ par l3 := (anc_of_three l3 hl3b hl3a).2.2.2.1
                have := lay_two_three (par l3) (by omega) hp4
                have : par 3 = 0 := by decide
                omega
            have hlne : l ≠ l3 := fun e => hne (e ▸ hanc3)
            exact hne ((fold_parents_of_tree hT₂ H.no4 H.no8 dw hl1 hl2 hl3a hl3b hlne hadj.symm hqw.symm).1.trans hanc3)
          -- Helper: if `w` has a parent in branch `1`, it has NO parent in branch `2`.
          have in_1_no_2 : ∀ {w : V}, G.dist x w = 4 →
              (∃ l, 10 ≤ l ∧ l < 22 ∧ anc l = 1 ∧ G.Adj (f₂ l) w) →
              ∀ l, 10 ≤ l → l < 22 → anc l = 2 → ¬G.Adj (f₂ l) w := by
            rintro w dw ⟨l1, hl1a, hl1b, ha1, h1w⟩ l2 hl2a hl2b ha2 h2w
            have hlne : l1 ≠ l2 := fun e => by rw [e] at ha1; omega
            have := (fold_parents_of_tree hT₂ H.no4 H.no8 dw hl1a hl1b hl2a hl2b hlne h1w.symm h2w.symm).1
            omega
          by_cases h_in1 : ∃ l, 10 ≤ l ∧ l < 22 ∧ anc l = 1 ∧ G.Adj (f₂ l) h
          · -- `h` is in branch `1`, so `k` must be in branch `3`! Swap branches `1 ↔ 2` via `fullAut 512`!
            have h_no2 := in_1_no_2 hxh h_in1
            have k_in3 : G.dist (f₂ 3) k = 3 := by
              rcases hub_in_3 with h3 | k3
              · obtain ⟨l1, hl1a, hl1b, ha1, h1w⟩ := h_in1
                exact absurd h1w (in_3_no_12 hxh h3 l1 hl1a hl1b (by omega))
              · exact k3
            have k_no2 : ∀ l, 10 ≤ l → l < 22 → anc l = 2 → ¬G.Adj (f₂ l) k :=
              fun l hl1 hl2 ha2 => in_3_no_12 hxk k_in3 l hl1 hl2 (by omega)
            have hT₃ := hT₂.comp (isAut_fullAut 512)
            obtain ⟨hhor3_adj, hhor3_all⟩ := horiz_transfer hT₂ (isAut_fullAut 512)
              (by decide : mapsEdgeSet (fullAut 512) [(10, 14)] [(10, 14)] = true)
              (by decide) hhor2_adj hhor2_all
            obtain ⟨rlist₃, hsnd₃, hnd₃, hv₃, hall₃⟩ := fold_transfer hT₂ (isAut_fullAut 512)
              (src := [(18, 20)]) (by decide) hnd₂
              (fun t ht => let hv := hv₂ t ht; ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2⟩)
              hall₂ (by rw [hsnd₂]; decide) (by decide) H.no4
            have h512 : ∀ l ∈ TreeChart.parents, anc l = 1 →
                10 ≤ fullAut 512 l ∧ fullAut 512 l < 22 ∧ anc (fullAut 512 l) = 2 := by decide +kernel
            exact refute_bc _ hT₃ hhor3_adj hhor3_all rlist₃ hsnd₃ hnd₃ hv₃ hall₃
              (fun l hl1 hl2 ha1 => by
                have hs := h512 l (TreeChart.mem_parents_iff.mpr ⟨hl1, hl2⟩) ha1
                exact h_no2 _ hs.1 hs.2.1 hs.2.2)
              (fun l hl1 hl2 ha1 => by
                have hs := h512 l (TreeChart.mem_parents_iff.mpr ⟨hl1, hl2⟩) ha1
                exact k_no2 _ hs.1 hs.2.1 hs.2.2)
          · by_cases k_in1 : ∃ l, 10 ≤ l ∧ l < 22 ∧ anc l = 1 ∧ G.Adj (f₂ l) k
            · -- `k` is in branch `1`, so `h` must be in branch `3`! Swap branches `1 ↔ 2` via `fullAut 512`!
              have k_no2 := in_1_no_2 hxk k_in1
              have h_in3 : G.dist (f₂ 3) h = 3 := by
                rcases hub_in_3 with h3 | k3
                · exact h3
                · obtain ⟨l1, hl1a, hl1b, ha1, h1w⟩ := k_in1
                  exact absurd h1w (in_3_no_12 hxk k3 l1 hl1a hl1b (by omega))
              have h_no2 : ∀ l, 10 ≤ l → l < 22 → anc l = 2 → ¬G.Adj (f₂ l) h :=
                fun l hl1 hl2 ha2 => in_3_no_12 hxh h_in3 l hl1 hl2 (by omega)
              have hT₃ := hT₂.comp (isAut_fullAut 512)
              obtain ⟨hhor3_adj, hhor3_all⟩ := horiz_transfer hT₂ (isAut_fullAut 512)
                (by decide : mapsEdgeSet (fullAut 512) [(10, 14)] [(10, 14)] = true)
                (by decide) hhor2_adj hhor2_all
              obtain ⟨rlist₃, hsnd₃, hnd₃, hv₃, hall₃⟩ := fold_transfer hT₂ (isAut_fullAut 512)
                (src := [(18, 20)]) (by decide) hnd₂
                (fun t ht => let hv := hv₂ t ht; ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2⟩)
                hall₂ (by rw [hsnd₂]; decide) (by decide) H.no4
              have h512 : ∀ l ∈ TreeChart.parents, anc l = 1 →
                  10 ≤ fullAut 512 l ∧ fullAut 512 l < 22 ∧ anc (fullAut 512 l) = 2 := by decide +kernel
              exact refute_bc _ hT₃ hhor3_adj hhor3_all rlist₃ hsnd₃ hnd₃ hv₃ hall₃
                (fun l hl1 hl2 ha1 => by
                  have hs := h512 l (TreeChart.mem_parents_iff.mpr ⟨hl1, hl2⟩) ha1
                  exact h_no2 _ hs.1 hs.2.1 hs.2.2)
                (fun l hl1 hl2 ha1 => by
                  have hs := h512 l (TreeChart.mem_parents_iff.mpr ⟨hl1, hl2⟩) ha1
                  exact k_no2 _ hs.1 hs.2.1 hs.2.2)
            · -- Neither hub is in branch `1` → both already lie in `rimBC_10_14`!
              push Not at h_in1 k_in1
              exact refute_bc _ hT₂ hhor2_adj hhor2_all rlist₂ hsnd₂ hnd₂ hv₂ hall₂ h_in1 k_in1
        · -- Universal orbit `r.2 ∈ orbits1h1fAll`:
          obtain ⟨hr1, hr2, hr3, hrn⟩ := orbits1h1fAll_spec r.2 hall_orb
          obtain ⟨hhor2_adj, hhor2_all⟩ := horiz_transfer hT₁ hσ₁ hmap_h
            (fun e he => by simp at he; subst he; exact ⟨hr1, hr2, hr3⟩)
            (fun d hd => by simp at hd; subst hd; exact he₁.2.2.2) hhor1_all
          obtain ⟨rlist₂, hsnd₂, hnd₂, hv₂, hall₂⟩ := fold_transfer hT₁ hσ₁
            (by decide : ∀ e ∈ [(18, 20)], 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 ∧ anc e.1 = anc e.2)
            hnd₁ (fun t ht => let hv := hv₁ t ht; ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2⟩)
            hall₁ (by rw [hsnd₁]; exact hmap_f) (by decide) H.no4
          obtain ⟨-, g, -, hErange, hE, hCl, hfar, hsurj⟩ := TreeChart.exists_labels hc hT₂
            (n := 43) (near := []) (hor := [r.2]) (rlist := rlist₂)
            (fun l hl hl' => by simp [excessOf]; exact cub3 (le_of_eq (hT₂.dists_three hl hl').1))
            (by simp) (fun e he => by simp at he; subst he; exact ⟨hr1, hr2, hr3⟩)
            hhor2_adj hhor2_all hnd₂ hv₂
            (fun r' dr' => nbrAt_le_two_of_tree hc hT₂ H.no4 H.no8 dr') hall₂
            (by rw [show rlist₂.length = 1 by rw [← List.length_map Prod.snd, hsnd₂]; rfl, hsnd₂]; exact hrn)
          rw [hsnd₂] at hErange hE hCl
          obtain ⟨ph, hph1, hph2, hgph, -⟩ := hsurj h hxh
          obtain ⟨pk, hpk1, hpk2, hgpk, -⟩ := hsurj k hxk
          have hph_m : ph ∈ allRim 43 := List.mem_map.mpr ⟨ph - 22, List.mem_range.mpr (by omega), by omega⟩
          have hpk_m : pk ∈ allRim 43 := List.mem_map.mpr ⟨pk - 22, List.mem_range.mpr (by omega), by omega⟩
          exact H.false_of_chart_labels_init0 g hErange hE hCl hfar hph2 hpk2 hgph hgpk
            (refuted_1h1f_all r.2 hall_orb ph pk hph_m hpk_m)

end Hyp

end MathProofs.ErdosGyarfas.DiameterFour.MixedHub43
