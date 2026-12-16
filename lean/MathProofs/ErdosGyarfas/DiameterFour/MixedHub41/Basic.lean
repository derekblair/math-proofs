import MathProofs.ErdosGyarfas.DiameterFour.TreeChart
import MathProofs.ErdosGyarfas.DiameterFour.MergedChart
import MathProofs.ErdosGyarfas.DiameterFour.L2Chart
import MathProofs.ErdosGyarfas.DiameterFour.TwoHubs
import MathProofs.ErdosGyarfas.DiameterFour.Completion
import MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.Basic
import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.Defs

/-!
# Mixed hubs (degrees 4 and 5) at order 41: hypotheses, geometry, and analytical exclusions

This module provides:
* `L2Chart` automorphism transfer lemmas (`l2horiz_transfer`, `l2fold_transfer`) and the
  merged-tree sibling-rim swap (`swap_rim_sibling`) for `CaseT0`.
* `Hyp`: the hypotheses of Claim M at order `41` (`|V| = 41`, diameter `≤ 4`, one degree-`4` hub
  `h`, one degree-`5` hub `k`, all other vertices cubic, no `C₄`, no `C₈`).
* `exists_w_edge` (Step 0): there exists an edge between two W-vertices (`3 ≤ dist h w, dist k w`).
* `no_disjoint_folds_tree` / `no_disjoint_folds_mtree`: two vertex-disjoint rim folds in the same
  branch always close a `C₈`.
* `no_b3_eq_2_of_wedge` (Step 2): from `no_t0`, every W-edge root has `b₃ ≤ 1`.
* Merged-tree distance/branch lemmas, `no_l3_edge_in_w_branch`, `no_l3_edge_in_mtree_w_branch`,
  `no_fold_in_merged_w_branch`, `no_second_edge_to_l3_of_b3_zero`, `no_t1_b3_eq_0`,
  `no_b3_t1_no_hor`, and `no_t3_same_branch`.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub41

open SimpleGraph Finset RootedTree TreeChart MergedTree MergedChart L2Chart
open MixedHub43.Defs MixedHub41.Defs

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### `L2Chart` automorphism transfer helpers -/

omit [Fintype V] [DecidableRel G.Adj] in
theorem l2horiz_transfer {m : Bool} {x : V} {f : ℕ → V} (_hL : IsL2Tree m G x f)
    {σ : ℕ → ℕ} (hσ : IsL2Aut m σ) {hor hor' : List (ℕ × ℕ)}
    (hmap : mapsEdgeSet σ hor' hor = true)
    (hhor'_v : ∀ e ∈ hor', 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 20)
    (hhor_adj : ∀ e ∈ hor, G.Adj (f e.1) (f e.2))
    (hhor_all : ∀ a b, 10 ≤ a → a < b → b < 20 → G.Adj (f a) (f b) → (a, b) ∈ hor) :
    (∀ e ∈ hor', G.Adj ((f ∘ σ) e.1) ((f ∘ σ) e.2)) ∧
    (∀ a b, 10 ≤ a → a < b → b < 20 → G.Adj ((f ∘ σ) a) ((f ∘ σ) b) → (a, b) ∈ hor') := by
  simp only [mapsEdgeSet, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem,
    decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at hmap
  obtain ⟨_, s20, slay, sinj, _, _, _⟩ := hσ
  have h10 : ∀ i, 10 ≤ i → i < 20 → 10 ≤ σ i ∧ σ i < 20 := fun i hi1 hi2 => by
    have hlt := s20 i (List.mem_range.mpr hi2)
    have hlay := slay i (List.mem_range.mpr hi2)
    unfold l2layer at hlay; split_ifs at hlay <;> omega
  refine ⟨fun e he => MixedHub43.adj_of_normEdge rfl (hhor_adj _ (hmap.1 e he)), ?_⟩
  intro a b ha hab hb hadj
  have ⟨sa1, sa2⟩ := h10 a ha (by omega)
  have ⟨sb1, sb2⟩ := h10 b (by omega) hb
  have hne : σ a ≠ σ b := fun eq => by
    have := sinj a (List.mem_range.mpr (by omega)) b (List.mem_range.mpr hb) eq; omega
  have hmem_hor : normEdge σ (a, b) ∈ hor := by
    unfold normEdge; dsimp only; split_ifs with hle
    · exact hhor_all (σ a) (σ b) sa1 (by omega) sb2 hadj
    · exact hhor_all (σ b) (σ a) sb1 (by omega) sa2 hadj.symm
  obtain ⟨e, he, hne_eq⟩ := hmap.2 _ hmem_hor
  have ⟨he1, he2, he3⟩ := hhor'_v e he
  have hse := MixedHub43.normEdge_eq_iff hne_eq
  have hne_ab := MixedHub43.normEdge_eq_iff (σ := σ) (e := (a, b)) (d := normEdge σ (a, b)) rfl
  rcases hse with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hne_ab with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · have e1 := sinj e.1 (List.mem_range.mpr (by omega)) a (List.mem_range.mpr (by omega)) (h1.trans h3.symm)
    have e2 := sinj e.2 (List.mem_range.mpr he3) b (List.mem_range.mpr hb) (h2.trans h4.symm)
    have heq : (a, b) = e := Prod.ext e1.symm e2.symm
    exact heq ▸ he
  · have e1 := sinj e.1 (List.mem_range.mpr (by omega)) b (List.mem_range.mpr hb) (h1.trans h4.symm)
    have e2 := sinj e.2 (List.mem_range.mpr he3) a (List.mem_range.mpr (by omega)) (h2.trans h3.symm)
    omega
  · have e1 := sinj e.1 (List.mem_range.mpr (by omega)) b (List.mem_range.mpr hb) (h1.trans h4.symm)
    have e2 := sinj e.2 (List.mem_range.mpr he3) a (List.mem_range.mpr (by omega)) (h2.trans h3.symm)
    omega
  · have e1 := sinj e.1 (List.mem_range.mpr (by omega)) a (List.mem_range.mpr (by omega)) (h1.trans h3.symm)
    have e2 := sinj e.2 (List.mem_range.mpr he3) b (List.mem_range.mpr hb) (h2.trans h4.symm)
    have heq : (a, b) = e := Prod.ext e1.symm e2.symm
    exact heq ▸ he

theorem l2fold_transfer {m : Bool} {x : V} {f : ℕ → V} (hL : IsL2Tree m G x f)
    {σ : ℕ → ℕ} (hσ : IsL2Aut m σ) {rlist : List (V × ℕ × ℕ)} {folds' : List (ℕ × ℕ)}
    (hfolds'_v : ∀ e ∈ folds', 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 20 ∧ l2anc m e.1 = l2anc m e.2)
    (hr_nd : (rlist.map Prod.fst).Nodup)
    (hr_v : ∀ t ∈ rlist, G.dist x t.1 = 4 ∧ 10 ≤ t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 20 ∧
      G.Adj t.1 (f t.2.1) ∧ G.Adj t.1 (f t.2.2))
    (hr_all : ∀ r, G.dist x r = 4 → 2 ≤ nbrAt G x r 3 → r ∈ rlist.map Prod.fst)
    (hmap : mapsEdgeSet σ folds' (rlist.map Prod.snd) = true)
    (hfolds'_nd : folds'.Nodup) (no4 : ¬HasCycleOfLength G 4) :
    ∃ rlist' : List (V × ℕ × ℕ), rlist'.map Prod.snd = folds' ∧
      (rlist'.map Prod.fst).Nodup ∧
      (∀ t ∈ rlist', G.dist x t.1 = 4 ∧ 10 ≤ t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 20 ∧
        l2anc m t.2.1 = l2anc m t.2.2 ∧ G.Adj t.1 ((f ∘ σ) t.2.1) ∧ G.Adj t.1 ((f ∘ σ) t.2.2)) ∧
      (∀ r, G.dist x r = 4 → 2 ≤ nbrAt G x r 3 → r ∈ rlist'.map Prod.fst) := by
  classical
  simp only [mapsEdgeSet, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem,
    decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at hmap
  obtain ⟨_, s20, _, sinj, _, _, _⟩ := hσ
  have hex : ∀ e : ℕ × ℕ, ∃ r : V,
      e ∈ folds' → ∃ t ∈ rlist, t.1 = r ∧ t.2 = normEdge σ e := by
    intro e
    by_cases he : e ∈ folds'
    · obtain ⟨t, ht, hteq⟩ := List.mem_map.mp (hmap.1 e he)
      exact ⟨t.1, fun _ => ⟨t, ht, rfl, hteq⟩⟩
    · exact ⟨x, fun h => (he h).elim⟩
  choose pick hpick using hex
  let rlist' : List (V × ℕ × ℕ) := folds'.map fun e => (pick e, e)
  have hsnd : rlist'.map Prod.snd = folds' := by simp [rlist', Function.comp_def]
  have hv : ∀ t ∈ rlist', G.dist x t.1 = 4 ∧ 10 ≤ t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 20 ∧
      l2anc m t.2.1 = l2anc m t.2.2 ∧ G.Adj t.1 ((f ∘ σ) t.2.1) ∧ G.Adj t.1 ((f ∘ σ) t.2.2) := by
    intro t ht
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    obtain ⟨t₀, ht₀, htr, hte⟩ := hpick e he
    obtain ⟨dr, _, _, _, a1, a2⟩ := hr_v t₀ ht₀
    obtain ⟨h1, h2, h3, h4⟩ := hfolds'_v e he
    refine ⟨htr ▸ dr, h1, h2, h3, h4, ?_, ?_⟩
    · rcases MixedHub43.normEdge_eq_iff hte.symm with ⟨p1, _⟩ | ⟨p1, _⟩
      · change G.Adj (pick e) (f (σ e.1)); rw [p1, ← htr]; exact a1
      · change G.Adj (pick e) (f (σ e.1)); rw [p1, ← htr]; exact a2
    · rcases MixedHub43.normEdge_eq_iff hte.symm with ⟨_, p2⟩ | ⟨_, p2⟩
      · change G.Adj (pick e) (f (σ e.2)); rw [p2, ← htr]; exact a2
      · change G.Adj (pick e) (f (σ e.2)); rw [p2, ← htr]; exact a1
  have hnd : (rlist'.map Prod.fst).Nodup := by
    simp only [rlist', List.map_map, Function.comp_def]
    refine hfolds'_nd.map_on ?_
    intro e₁ he₁ e₂ he₂ heq
    obtain ⟨t₁, ht₁, htr₁, hte₁⟩ := hpick e₁ he₁
    obtain ⟨t₂, ht₂, htr₂, hte₂⟩ := hpick e₂ he₂
    have ht12 : t₁ = t₂ := by
      have hfst : t₁.1 = t₂.1 := htr₁.trans (heq.trans htr₂.symm)
      obtain ⟨i₁, hi₁, hti₁⟩ := List.getElem_of_mem ht₁
      obtain ⟨i₂, hi₂, hti₂⟩ := List.getElem_of_mem ht₂
      have heq_idx : i₁ = i₂ := (List.nodup_iff_injective_getElem.mp hr_nd)
        (a₁ := ⟨i₁, by simpa using hi₁⟩) (a₂ := ⟨i₂, by simpa using hi₂⟩)
        (by simp [hti₁, hti₂, hfst]) |> congrArg Fin.val
      have hge : rlist[i₁] = rlist[i₂] := by congr 1
      exact hti₁.symm.trans (hge.trans hti₂)
    have hne_eq : normEdge σ e₁ = normEdge σ e₂ := hte₁.symm.trans (congrArg Prod.snd ht12 |>.trans hte₂)
    obtain ⟨h11, h12, h13, _⟩ := hfolds'_v e₁ he₁
    obtain ⟨h21, h22, h23, _⟩ := hfolds'_v e₂ he₂
    rcases MixedHub43.normEdge_eq_iff hne_eq with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;>
    rcases MixedHub43.normEdge_eq_iff (σ := σ) (e := e₂) (d := normEdge σ e₂) rfl with ⟨q1, q2⟩ | ⟨q1, q2⟩
    · exact Prod.ext
        (sinj _ (List.mem_range.mpr (by omega)) _ (List.mem_range.mpr (by omega)) (p1.trans q1.symm))
        (sinj _ (List.mem_range.mpr h13) _ (List.mem_range.mpr h23) (p2.trans q2.symm))
    · have := sinj _ (List.mem_range.mpr (by omega)) _ (List.mem_range.mpr h23) (p1.trans q2.symm)
      have := sinj _ (List.mem_range.mpr h13) _ (List.mem_range.mpr (by omega)) (p2.trans q1.symm); omega
    · have := sinj _ (List.mem_range.mpr (by omega)) _ (List.mem_range.mpr h23) (p1.trans q2.symm)
      have := sinj _ (List.mem_range.mpr h13) _ (List.mem_range.mpr (by omega)) (p2.trans q1.symm); omega
    · exact Prod.ext
        (sinj _ (List.mem_range.mpr (by omega)) _ (List.mem_range.mpr (by omega)) (p1.trans q1.symm))
        (sinj _ (List.mem_range.mpr h13) _ (List.mem_range.mpr h23) (p2.trans q2.symm))
  have hall : ∀ r, G.dist x r = 4 → 2 ≤ nbrAt G x r 3 → r ∈ rlist'.map Prod.fst := by
    intro r dr h2
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (hr_all r dr h2)
    obtain ⟨e, he, hne_eq⟩ := hmap.2 t.2 (List.mem_map.mpr ⟨t, ht, rfl⟩)
    obtain ⟨t₀, ht₀, htr₀, hte₀⟩ := hpick e he
    have heq : t.1 = pick e := by
      by_contra hneq
      have hv1 := hr_v t ht; have hv2 := hr_v t₀ ht₀
      have ht2eq : t₀.2 = t.2 := hte₀.trans hne_eq
      rw [ht2eq] at hv2
      exact l2_fold_pair_ne hL no4 (htr₀.symm ▸ hneq) (by omega) hv1.2.2.2.1 (by omega)
        hv1.2.2.2.2.1 hv1.2.2.2.2.2 hv2.2.2.2.2.1 hv2.2.2.2.2.2
    rw [heq]; exact List.mem_map.mpr ⟨(pick e, e), List.mem_map.mpr ⟨e, he, rfl⟩, rfl⟩
  exact ⟨rlist', hsnd, hnd, hv, hall⟩

/-! ### Sibling rim-label swap for symmetric chart pairs -/

omit [Fintype V] [DecidableRel G.Adj] in
/-- Swapping two open rim labels `a, b` that are exchanged by a chart automorphism (e.g., two fresh
rim children of the same layer-three parent) preserves all chart-labelling obligations. -/
theorem swap_rim_labels {n : ℕ} {E : List (ℕ × ℕ)} {cl : List ℕ} {g : ℕ → V} {a b : ℕ}
    (ha : a < n) (hb : b < n) (ha_nc : a ∉ cl) (hb_nc : b ∉ cl)
    (hE_sym : ∀ e ∈ E,
      ((if e.1 = a then b else if e.1 = b then a else e.1),
       (if e.2 = a then b else if e.2 = b then a else e.2)) ∈ E)
    (hE : ∀ e ∈ E, G.Adj (g e.1) (g e.2))
    (hCl : ∀ i ∈ cl, ∀ w, G.Adj (g i) w → ∃ j, ((i, j) ∈ E ∨ (j, i) ∈ E) ∧ w = g j)
    (hfar : ∀ i < n, i ∉ cl → 4 ≤ G.dist (g 0) (g i)) (h0_cl : 0 ∈ cl) :
    let sw : ℕ → ℕ := fun k => if k = a then b else if k = b then a else k
    (∀ e ∈ E, G.Adj ((g ∘ sw) e.1) ((g ∘ sw) e.2)) ∧
    (∀ i ∈ cl, ∀ w, G.Adj ((g ∘ sw) i) w → ∃ j, ((i, j) ∈ E ∨ (j, i) ∈ E) ∧ w = (g ∘ sw) j) ∧
    (∀ i < n, i ∉ cl → 4 ≤ G.dist ((g ∘ sw) 0) ((g ∘ sw) i)) := by
  intro sw
  have hsw_inv : ∀ k, sw (sw k) = k := fun k => by
    dsimp [sw]; split_ifs <;> omega
  have hsw_cl : ∀ i ∈ cl, sw i = i := fun i hi => by
    have hia : i ≠ a := fun e => ha_nc (e ▸ hi)
    have hib : i ≠ b := fun e => hb_nc (e ▸ hi)
    simp [sw, hia, hib]
  refine ⟨fun e he => hE _ (hE_sym e he), ?_, ?_⟩
  · intro i hi w hw
    have hsi := hsw_cl i hi
    simp only [Function.comp_apply, hsi] at hw
    obtain ⟨j, hj, rfl⟩ := hCl i hi w hw
    refine ⟨sw j, ?_, by simp only [Function.comp_apply, hsw_inv]⟩
    rcases hj with h | h
    · left; have := hE_sym (i, j) h; simpa [sw, hsi] using this
    · right; have := hE_sym (j, i) h; simpa [sw, hsi] using this
  · intro i hi hnc
    simp only [Function.comp_apply, hsw_cl 0 h0_cl]
    dsimp [sw]; split_ifs
    · exact hfar b hb hb_nc
    · exact hfar a ha ha_nc
    · exact hfar i hi hnc

/-! ### Merged-tree distance and branch helpers -/

private theorem or_mod2 (a b : ℕ) : (a ||| b) % 2 = 1 ↔ a % 2 = 1 ∨ b % 2 = 1 := by
  have h0 : ∀ n : ℕ, n % 2 = 1 ↔ n.testBit 0 = true := fun n => by
    rw [Nat.testBit_zero]; simp
  rw [h0, h0, h0, Nat.testBit_or, Bool.or_eq_true]

theorem mtree_dist_ge_three_of_mask_zero {x : V} {f : ℕ → V} (hc : G.Connected)
    (hM : IsMTree G x f) (h1 : horiz G x 1 = 0)
    {b lu : ℕ} (hb : 0 < b) (hb' : b < 4) (hlu : 10 ≤ lu) (hlu' : lu < 21)
    (hzero : (mLabelMask lu >>> (b - 1)) % 2 = 0) : 3 ≤ G.dist (f lu) (f b) := by
  have db : G.dist x (f b) = 1 := by rw [hM.dist b (by omega)]; exact lay_one b (by omega) hb hb'
  have dlu : G.dist x (f lu) = 3 := hM.dist_three hlu hlu'
  rw [SimpleGraph.dist_comm]
  by_contra hlt
  have hge2 : 2 ≤ G.dist (f b) (f lu) := by have := dist_le_dist_add hc x (f b) (f lu); omega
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

omit [Fintype V] [DecidableRel G.Adj] in
theorem mtree_dist_eq_two_of_mask_one {x : V} {f : ℕ → V} (hc : G.Connected)
    (hM : IsMTree G x f) {b lu : ℕ} (hb : 0 < b) (hb' : b < 4)
    (hlu : 10 ≤ lu) (hlu' : lu < 21) (hone : (mLabelMask lu >>> (b - 1)) % 2 = 1) :
    G.dist (f b) (f lu) = 2 := by
  have db : G.dist x (f b) = 1 := by rw [hM.dist b (by omega)]; exact lay_one b (by omega) hb hb'
  have dlu : G.dist x (f lu) = 3 := hM.dist_three hlu hlu'
  have hge2 : 2 ≤ G.dist (f b) (f lu) := by have := dist_le_dist_add hc x (f b) (f lu); omega
  have hpath : ∀ br ∈ [1, 2, 3], ∀ u ∈ mparents, (mLabelMask u >>> (br - 1)) % 2 = 1 →
      ∃ p ∈ List.range 10, 4 ≤ p ∧
        ((br, p) ∈ mtree ∨ (p, br) ∈ mtree) ∧ ((p, u) ∈ mtree ∨ (u, p) ∈ mtree) := by
    decide +kernel
  obtain ⟨p, _, _, hm1, hm2⟩ := hpath b (by simp; omega) lu (mem_mparents_iff.mpr ⟨hlu, hlu'⟩) hone
  have hadj_mt : ∀ e ∈ mtree, G.Adj (f e.1) (f e.2) := by
    intro e he
    have hspec : ∀ p ∈ mtree, (p = (6, 10)) ∨ (0 < p.2 ∧ p.2 < 21 ∧ p.1 = mpar p.2) := by decide
    rcases hspec e he with rfl | ⟨h1, h2, h3⟩
    · exact hM.adj₂
    · rw [h3]; exact hM.adj e.2 h1 h2
  have a1 : G.Adj (f b) (f p) := by
    rcases hm1 with h | h; exact hadj_mt _ h; exact (hadj_mt _ h).symm
  have a2 : G.Adj (f p) (f lu) := by
    rcases hm2 with h | h; exact hadj_mt _ h; exact (hadj_mt _ h).symm
  have hle2 : G.dist (f b) (f lu) ≤ 2 := by
    have := dist_le_dist_add hc (f b) (f p) (f lu)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr a1, SimpleGraph.dist_eq_one_iff_adj.mpr a2] at this; omega
  omega

theorem mtree_rim_parent_in_branch {x : V} {f : ℕ → V} (hc : G.Connected)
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

theorem mtree_horiz_of_dist_three {x : V} {f : ℕ → V} (hc : G.Connected)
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

/-! ### Hypotheses of `MixedHub41` (`|V| = 41`) -/

/-- Hypotheses of Claim M at order `41`: diameter `≤ 4`, one degree-`4` hub `h`, one degree-`5`
hub `k`, all other vertices cubic, no `C₄`, no `C₈`. -/
structure Hyp (G : SimpleGraph V) [DecidableRel G.Adj] (h k : V) : Prop where
  card : Fintype.card V = 41
  diam : DiamLE G 4
  dh : G.degree h = 4
  dk : G.degree k = 5
  cubic : ∀ v, v ≠ h → v ≠ k → G.degree v = 3
  no4 : ¬HasCycleOfLength G 4
  no8 : ¬HasCycleOfLength G 8

variable {h k : V}

namespace Hyp

variable (H : Hyp G h k)
include H

theorem conn : G.Connected := H.diam.1

theorem ne : h ≠ k := by
  intro e; have := H.dh; rw [e, H.dk] at this; omega

/-- Excess of layer three at any vertex `w`: `1` if `dist w h = 3`, `+ 2` if `dist w k = 3`. -/
theorem excess_eq (w : V) :
    ∑ u ∈ layer G w 3, (G.degree u - 3) =
      (if G.dist w h = 3 then 1 else 0) + (if G.dist w k = 3 then 2 else 0) := by
  classical
  have hsub : ∀ u ∈ layer G w 3,
      G.degree u - 3 = (if u = h then 1 else 0) + (if u = k then 2 else 0) := by
    intro u _
    by_cases uh : u = h
    · subst uh; rw [H.dh]; simp [H.ne]
    · by_cases uk : u = k
      · subst uk; rw [H.dk]; simp [uh]
      · rw [H.cubic u uh uk]; simp [uh, uk]
  rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_ite_eq']
    by_cases hm : h ∈ layer G w 3
    · simp [hm, mem_layer.mp hm]
    · have hne : G.dist w h ≠ 3 := fun e => hm (mem_layer.mpr e)
      simp [hm, hne]
  · rw [Finset.sum_ite_eq']
    by_cases hm : k ∈ layer G w 3
    · simp [hm, mem_layer.mp hm]
    · have hne : G.dist w k ≠ 3 := fun e => hm (mem_layer.mpr e)
      simp [hm, hne]

theorem excess_le (w : V) : ∑ u ∈ layer G w 3, (G.degree u - 3) ≤ 3 := by
  rw [H.excess_eq]; split_ifs <;> omega

/-- **Deficit identity at a W-root (`|V| = 41`).**
`7 horiz₁ + 3 horiz₂ + horiz₃ + 10 b₂ + 4 b₃ + b₄ = 5 + t`. -/
theorem identity {w : V} (hw : 3 ≤ G.dist h w) (hw' : 3 ≤ G.dist k w) :
    7 * horiz G w 1 + 3 * horiz G w 2 + horiz G w 3 +
      10 * surplus G w 2 + 4 * surplus G w 3 + surplus G w 4 =
      5 + ∑ u ∈ layer G w 3, (G.degree u - 3) := by
  have hmin := min_degree_of_two_hubs (by rw [H.dh]; omega) (by rw [H.dk]; omega) H.cubic
  have := wroot_identity H.diam hmin H.cubic hw hw'
  have := H.card
  omega

theorem horiz_one_eq_zero {w : V} (hw : 3 ≤ G.dist h w) (hw' : 3 ≤ G.dist k w) :
    horiz G w 1 = 0 := by
  have := H.identity hw hw'; have := H.excess_le w; obtain ⟨m, hm⟩ := even_horiz (G := G) w 1; omega

theorem surplus_two_eq_zero {w : V} (hw : 3 ≤ G.dist h w) (hw' : 3 ≤ G.dist k w) :
    surplus G w 2 = 0 := by
  have := H.identity hw hw'; have := H.excess_le w; omega

theorem surplus_three_le_two {w : V} (hw : 3 ≤ G.dist h w) (hw' : 3 ≤ G.dist k w) :
    surplus G w 3 ≤ 2 := by
  have := H.identity hw hw'; have := H.excess_le w; omega

/-- A W-root lies at distance at least `3` from both hubs `h` and `k`. -/
def IsW (_H : Hyp G h k) (w : V) : Prop := 3 ≤ G.dist h w ∧ 3 ≤ G.dist k w

/-- A W-edge root is a W-vertex adjacent to another W-vertex. -/
def IsWEdgeRoot (H : Hyp G h k) (x : V) : Prop := H.IsW x ∧ ∃ y, G.Adj x y ∧ H.IsW y

/-! ### Step 0: existence of a W-edge (`exists_w_edge`) -/

/-- **Step 0 (`exists_w_edge`).** In any order-`41` mixed-hub graph of diameter `≤ 4`, the W-set
`V \ (B₂(h) ∪ B₂(k))` cannot be independent: there exist adjacent W-vertices `x, y`. -/
theorem exists_w_edge : ∃ x : V, H.IsWEdgeRoot x := by
  classical
  have hc := H.conn
  let B : Finset V := ball G h 2 ∪ ball G k 2
  let W : Finset V := univ.filter fun w => 3 ≤ G.dist h w ∧ 3 ≤ G.dist k w
  let S : Finset V := B.filter fun s => 2 ≤ G.dist h s ∧ 2 ≤ G.dist k s
  have hW_disj : Disjoint B W := by
    rw [Finset.disjoint_left]; intro w hB hW
    simp only [B, mem_union, mem_ball] at hB
    simp only [W, mem_filter, mem_univ, true_and] at hW; omega
  have hBW_univ : B ∪ W = univ := by
    ext w; simp only [mem_union, B, W, mem_ball, mem_filter, mem_univ, true_and, iff_true]
    by_cases h1 : G.dist h w ≤ 2
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : G.dist k w ≤ 2
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨by omega, by omega⟩
  have hBW_card : #B + #W = 41 := by
    have := card_union_of_disjoint hW_disj; rw [hBW_univ, card_univ, H.card] at this; exact this.symm
  -- If `W` were independent, double-counting edges between `W` and `S` gives `3 * #W ≤ 2 * #S`.
  by_contra hno
  have hind : ∀ w ∈ W, ∀ v, G.Adj w v → v ∈ S := by
    intro w hw v hwv
    have hww : H.IsW w := (mem_filter.mp hw).2
    have hnw : ¬H.IsW v := fun hv => hno ⟨w, hww, v, hwv, hv⟩
    have d1 := dist_adj_le hc h hwv
    have d2 := dist_adj_le hc k hwv
    have hB : v ∈ B := by
      simp only [B, mem_union, mem_ball]
      by_contra hnb; push Not at hnb; exact hnw ⟨by omega, by omega⟩
    have hh_ge : 2 ≤ G.dist h v := by have := hww.1; omega
    have hk_ge : 2 ≤ G.dist k v := by have := hww.2; omega
    exact mem_filter.mpr ⟨hB, hh_ge, hk_ge⟩
  have hdouble : 3 * #W ≤ 2 * #S := by
    have hW_sum : 3 * #W = ∑ w ∈ W, #(S.filter (G.Adj w)) := by
      have hpt : ∀ w ∈ W, #(S.filter (G.Adj w)) = 3 := fun w hw => by
        have hww := (mem_filter.mp hw).2
        have heq : S.filter (G.Adj w) = G.neighborFinset w := by
          ext v; simp only [mem_filter, mem_neighborFinset]
          exact ⟨fun h => h.2, fun h => ⟨hind w hw v h, h⟩⟩
        rw [heq, card_neighborFinset_eq_degree]
        exact H.cubic w (fun e => by subst e; simp at hww) (fun e => by subst e; simp at hww)
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_comm]
    have hS_sum : ∑ s ∈ S, #(W.filter (G.Adj s)) ≤ 2 * #S := by
      have hpt : ∀ s ∈ S, #(W.filter (G.Adj s)) ≤ 2 := fun s hs => by
        have hss := mem_filter.mp hs
        have hB := hss.1; have hd := hss.2
        have hs_cub : G.degree s = 3 := H.cubic s (fun e => by subst e; simp at hd) (fun e => by subst e; simp at hd)
        -- `s ∈ B` and `dist h s ≥ 2, dist k s ≥ 2`, so `dist h s = 2` or `dist k s = 2`, giving a parent outside `W`.
        have hex_p : ∃ p, G.Adj s p ∧ p ∉ W := by
          simp only [B, mem_union, mem_ball] at hB
          rcases hB with h1 | h2
          · obtain ⟨p, hps, dp⟩ := exists_parent hc h (v := s) (by omega)
            refine ⟨p, hps.symm, fun hpW => by have := (mem_filter.mp hpW).2.1; omega⟩
          · obtain ⟨p, hps, dp⟩ := exists_parent hc k (v := s) (by omega)
            refine ⟨p, hps.symm, fun hpW => by have := (mem_filter.mp hpW).2.2; omega⟩
        obtain ⟨p, hsp, hpnW⟩ := hex_p
        have hsub : W.filter (G.Adj s) ⊆ (G.neighborFinset s).erase p := by
          intro w hw; rw [mem_filter] at hw
          exact mem_erase.mpr ⟨fun e => hpnW (e ▸ hw.1), (mem_neighborFinset ..).mpr hw.2⟩
        have hc1 := card_le_card hsub
        rw [card_erase_of_mem ((mem_neighborFinset ..).mpr hsp), card_neighborFinset_eq_degree, hs_cub] at hc1
        omega
      calc ∑ s ∈ S, #(W.filter (G.Adj s))
          ≤ ∑ _s ∈ S, 2 := sum_le_sum hpt
        _ = 2 * #S := by rw [sum_const, smul_eq_mul, mul_comm]
    have hswap : ∑ w ∈ W, #(S.filter (G.Adj w)) = ∑ s ∈ S, #(W.filter (G.Adj s)) := by
      simp_rw [card_filter]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun w _ => by
        by_cases h : G.Adj w s
        · simp [h, h.symm]
        · have h' : ¬G.Adj s w := fun h2 => h h2.symm
          simp [h, h']
    omega
  -- Split on whether `h` and `k` are adjacent!
  by_cases hadj : G.Adj h k
  · -- Case 1: `G.Adj h k`. Then `B₁(h) ∪ B₁(k)` has `≤ 9` vertices (`≤ 7` distinct from `h, k`),
    -- so `#S ≤ 14`, `#B ≤ 23`, `#W ≥ 18`, giving `54 ≤ 3 * #W ≤ 2 * #S ≤ 28`.
    let B1 : Finset V := ball G h 1 ∪ ball G k 1
    have hB1_card : #B1 ≤ 9 := by
      have c_h : #(ball G h 1) = 5 := by
        have hdj : Disjoint (layer G h 0) (layer G h 1) := by
          rw [Finset.disjoint_left]; intro v h0 h1; rw [mem_layer] at h0 h1; omega
        have heq : ball G h 1 = layer G h 0 ∪ layer G h 1 := by
          ext v; simp only [mem_ball, mem_union, mem_layer]; omega
        rw [heq, card_union_of_disjoint hdj, layer_zero hc, card_singleton, layer_one,
          card_neighborFinset_eq_degree, H.dh]
      have c_k : #(ball G k 1) = 6 := by
        have hdj : Disjoint (layer G k 0) (layer G k 1) := by
          rw [Finset.disjoint_left]; intro v h0 h1; rw [mem_layer] at h0 h1; omega
        have heq : ball G k 1 = layer G k 0 ∪ layer G k 1 := by
          ext v; simp only [mem_ball, mem_union, mem_layer]; omega
        rw [heq, card_union_of_disjoint hdj, layer_zero hc, card_singleton, layer_one,
          card_neighborFinset_eq_degree, H.dk]
      have hinter : ({h, k} : Finset V) ⊆ ball G h 1 ∩ ball G k 1 := by
        intro v hv; simp only [mem_insert, mem_singleton] at hv
        rw [mem_inter, mem_ball, mem_ball]
        rcases hv with rfl | rfl
        · exact ⟨by simp, by rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm]⟩
        · exact ⟨by rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj], by simp⟩
      have hi2 : 2 ≤ #(ball G h 1 ∩ ball G k 1) := by
        have := card_le_card hinter; rwa [card_pair H.ne] at this
      have hu : #B1 + #(ball G h 1 ∩ ball G k 1) = #(ball G h 1) + #(ball G k 1) :=
        card_union_add_card_inter (ball G h 1) (ball G k 1)
      omega
    have hB_eq : B = B1 ∪ S := by
      ext v; simp only [B, B1, S, mem_union, mem_ball, mem_filter]
      constructor
      · intro hv
        by_cases h1 : G.dist h v ≤ 1
        · exact Or.inl (Or.inl h1)
        · by_cases h2 : G.dist k v ≤ 1
          · exact Or.inl (Or.inr h2)
          · exact Or.inr ⟨hv, by omega, by omega⟩
      · rintro ((h1 | h2) | ⟨hv, -⟩)
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
        · exact hv
    have hS_bound : #S ≤ 14 := by
      let B1' : Finset V := B1.filter fun u => u ≠ h ∧ u ≠ k
      have hB1'_card : #B1' ≤ 7 := by
        have hsub : B1' ⊆ (B1.erase h).erase k := by
          intro u hu; rw [mem_filter] at hu
          exact mem_erase.mpr ⟨hu.2.2, mem_erase.mpr ⟨hu.2.1, hu.1⟩⟩
        have hhB1 : h ∈ B1 := mem_union.mpr (Or.inl (mem_ball.mpr (by simp)))
        have hkB1 : k ∈ B1.erase h := mem_erase.mpr ⟨H.ne.symm, mem_union.mpr (Or.inr (mem_ball.mpr (by simp)))⟩
        have hc1 := card_le_card hsub
        rw [card_erase_of_mem hkB1, card_erase_of_mem hhB1] at hc1; omega
      have hS_sub : S ⊆ B1'.biUnion fun u => (G.neighborFinset u).filter fun v => 2 ≤ G.dist h v ∧ 2 ≤ G.dist k v := by
        intro v hv
        have ⟨hBv, hd1, hd2⟩ := mem_filter.mp hv
        rw [mem_biUnion]
        simp only [B, mem_union, mem_ball] at hBv
        rcases hBv with hle | hle
        · obtain ⟨u, huv, du⟩ := exists_parent hc h (v := v) (by omega)
          have duh : u ≠ h := fun e => by rw [e, SimpleGraph.dist_self] at du; omega
          have duk : u ≠ k := fun e => by rw [e] at huv; have := dist_adj_le hc k huv; rw [SimpleGraph.dist_self] at this; omega
          refine ⟨u, mem_filter.mpr ⟨mem_union.mpr (Or.inl (mem_ball.mpr (by omega))), duh, duk⟩,
            mem_filter.mpr ⟨(mem_neighborFinset ..).mpr huv, hd1, hd2⟩⟩
        · obtain ⟨u, huv, du⟩ := exists_parent hc k (v := v) (by omega)
          have duk : u ≠ k := fun e => by rw [e, SimpleGraph.dist_self] at du; omega
          have duh : u ≠ h := fun e => by rw [e] at huv; have := dist_adj_le hc h huv; rw [SimpleGraph.dist_self] at this; omega
          refine ⟨u, mem_filter.mpr ⟨mem_union.mpr (Or.inr (mem_ball.mpr (by omega))), duh, duk⟩,
            mem_filter.mpr ⟨(mem_neighborFinset ..).mpr huv, hd1, hd2⟩⟩
      have hpt : ∀ u ∈ B1', #((G.neighborFinset u).filter fun v => 2 ≤ G.dist h v ∧ 2 ≤ G.dist k v) ≤ 2 := by
        intro u hu
        have ⟨huB1, huh, huk⟩ := mem_filter.mp hu
        have huc : G.degree u = 3 := H.cubic u huh huk
        have hex_p : ∃ p, G.Adj u p ∧ ¬(2 ≤ G.dist h p ∧ 2 ≤ G.dist k p) := by
          simp only [B1, mem_union, mem_ball] at huB1
          rcases huB1 with h1 | h2
          · exact ⟨h, SimpleGraph.dist_eq_one_iff_adj.mp (by
              have hne0 : G.dist h u ≠ 0 := fun e => huh ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp e).resolve_right fun r => r (hc h u)).symm
              omega) |>.symm, by simp⟩
          · exact ⟨k, SimpleGraph.dist_eq_one_iff_adj.mp (by
              have hne0 : G.dist k u ≠ 0 := fun e => huk ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp e).resolve_right fun r => r (hc k u)).symm
              omega) |>.symm, by simp⟩
        obtain ⟨p, hup, hnp⟩ := hex_p
        have hs' : (G.neighborFinset u).filter (fun v => 2 ≤ G.dist h v ∧ 2 ≤ G.dist k v) ⊆ (G.neighborFinset u).erase p := by
          intro v hv; rw [mem_filter] at hv
          exact mem_erase.mpr ⟨fun e => hnp (e ▸ hv.2), hv.1⟩
        have hc1 := card_le_card hs'
        rw [card_erase_of_mem ((mem_neighborFinset ..).mpr hup), card_neighborFinset_eq_degree, huc] at hc1; omega
      calc #S ≤ #(B1'.biUnion fun u => (G.neighborFinset u).filter fun v => 2 ≤ G.dist h v ∧ 2 ≤ G.dist k v) :=
            card_le_card hS_sub
        _ ≤ ∑ u ∈ B1', #((G.neighborFinset u).filter fun v => 2 ≤ G.dist h v ∧ 2 ≤ G.dist k v) := card_biUnion_le
        _ ≤ ∑ _u ∈ B1', 2 := sum_le_sum hpt
        _ = 2 * #B1' := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ 14 := by omega
    have hB_le : #B ≤ 23 := by
      rw [hB_eq]; have := card_union_le B1 S; omega
    omega
  · -- Case 2: `¬G.Adj h k`. Then `|L₂(h)| ≤ 8`, `|L₂(k)| ≤ 10`, `|B₂(h)| ≤ 13`, `|B₂(k)| ≤ 16`,
    -- and `B₂(h) ∩ B₂(k) ≠ ∅` (midpoint of geodesic `h..k` of length `≤ 4`), so `#B ≤ 28`, `#W ≥ 13`,
    -- `#S ≤ |L₂(h)| + |L₂(k)| ≤ 18`, giving `39 ≤ 3 * #W ≤ 2 * #S ≤ 36`.
    have hl2_h : #(layer G h 2) ≤ 8 := by
      have h2 : #(layer G h 2) ≤ ∑ u ∈ G.neighborFinset h, (G.degree u - 1) := by
        simpa [layer_one] using card_layer_succ_le hc h (i := 1) le_rfl
      have hpt : ∀ u ∈ G.neighborFinset h, G.degree u - 1 = 2 := fun u hu => by
        rw [mem_neighborFinset] at hu
        have hnk : u ≠ k := fun e => hadj (e ▸ hu)
        rw [H.cubic u hu.ne.symm hnk]
      rw [Finset.sum_congr rfl hpt, sum_const, card_neighborFinset_eq_degree, H.dh, smul_eq_mul] at h2
      omega
    have hl2_k : #(layer G k 2) ≤ 10 := by
      have h2 : #(layer G k 2) ≤ ∑ u ∈ G.neighborFinset k, (G.degree u - 1) := by
        simpa [layer_one] using card_layer_succ_le hc k (i := 1) le_rfl
      have hpt : ∀ u ∈ G.neighborFinset k, G.degree u - 1 = 2 := fun u hu => by
        rw [mem_neighborFinset] at hu
        have hnh : u ≠ h := fun e => hadj (e ▸ hu).symm
        rw [H.cubic u hnh hu.ne.symm]
      rw [Finset.sum_congr rfl hpt, sum_const, card_neighborFinset_eq_degree, H.dk, smul_eq_mul] at h2
      omega
    have b2_h : #(ball G h 2) ≤ 13 := by
      have hb := card_le_card (ball_two_subset (G := G) h)
      have u1 := card_union_le (layer G h 0 ∪ layer G h 1) (layer G h 2)
      have u2 := card_union_le (layer G h 0) (layer G h 1)
      have l0 : #(layer G h 0) = 1 := by rw [layer_zero hc, card_singleton]
      have l1 : #(layer G h 1) = 4 := by rw [layer_one, card_neighborFinset_eq_degree, H.dh]
      omega
    have b2_k : #(ball G k 2) ≤ 16 := by
      have hb := card_le_card (ball_two_subset (G := G) k)
      have u1 := card_union_le (layer G k 0 ∪ layer G k 1) (layer G k 2)
      have u2 := card_union_le (layer G k 0) (layer G k 1)
      have l0 : #(layer G k 0) = 1 := by rw [layer_zero hc, card_singleton]
      have l1 : #(layer G k 1) = 5 := by rw [layer_one, card_neighborFinset_eq_degree, H.dk]
      omega
    -- Nonempty intersection of `ball G h 2` and `ball G k 2` (since `G.dist h k ≤ 4`):
    have hinter : 1 ≤ #(ball G h 2 ∩ ball G k 2) := by
      have hdk4 : G.dist h k ≤ 4 := H.diam.2 h k
      by_cases hle2 : G.dist h k ≤ 2
      · exact Finset.card_pos.mpr ⟨k, mem_inter.mpr ⟨mem_ball.mpr hle2, mem_ball.mpr (by simp)⟩⟩
      · obtain ⟨p, hpk, dp⟩ := exists_parent hc h (v := k) (by omega)
        by_cases hp2 : G.dist h p ≤ 2
        · have dkp : G.dist k p = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hpk.symm
          exact Finset.card_pos.mpr ⟨p, mem_inter.mpr ⟨mem_ball.mpr hp2, mem_ball.mpr (by omega)⟩⟩
        · obtain ⟨m, hmp, dm⟩ := exists_parent hc h (v := p) (by omega)
          have dkm : G.dist k m ≤ 2 := by
            have t := dist_le_dist_add hc k p m
            rw [SimpleGraph.dist_eq_one_iff_adj.mpr hpk.symm, SimpleGraph.dist_eq_one_iff_adj.mpr hmp.symm] at t
            omega
          exact Finset.card_pos.mpr ⟨m, mem_inter.mpr ⟨mem_ball.mpr (by omega), mem_ball.mpr dkm⟩⟩
    have hB_le : #B ≤ 28 := by
      have hu : #B + #(ball G h 2 ∩ ball G k 2) = #(ball G h 2) + #(ball G k 2) :=
        card_union_add_card_inter (ball G h 2) (ball G k 2)
      omega
    have hS_sub : S ⊆ layer G h 2 ∪ layer G k 2 := by
      intro s hs; have ⟨hB, d1, d2⟩ := mem_filter.mp hs
      simp only [B, mem_union, mem_ball] at hB
      simp only [mem_union, mem_layer]; omega
    have hS_le : #S ≤ 18 := by
      have h1 := card_le_card hS_sub
      have h2 := card_union_le (layer G h 2) (layer G k 2)
      omega
    omega

/-! ### Chart refutation dispatch at order `41` -/

theorem false_of_chart_labels_init0 (g : ℕ → V) {E : List (ℕ × ℕ)} {cl : List ℕ}
    (hErange : ∀ e ∈ E, e.1 < 41 ∧ e.2 < 41) (hE : ∀ e ∈ E, G.Adj (g e.1) (g e.2))
    (hCl : ∀ i ∈ cl, ∀ w, G.Adj (g i) w → ∃ j, ((i, j) ∈ E ∨ (j, i) ∈ E) ∧ w = g j)
    (hfar : ∀ i < 41, i ∉ cl → 4 ≤ G.dist (g 0) (g i)) {p q : ℕ} (hp : p < 41) (hq : q < 41)
    (hgp : g p = h) (hgq : g q = k)
    (href : Completion.Refuted 41 [(p, 4), (q, 5)] (Completion.init 41 E cl 0 0)) : False := by
  have hb := Completion.bijective_of_labelling g hErange hCl hfar (by omega) H.diam H.card
  have inj : ∀ {i j}, i < 41 → j < 41 → g i = g j → i = j := fun {i j} hi hj e =>
    congrArg Fin.val (hb.1 (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) e)
  have hpq : p ≠ q := fun e => H.ne (by rw [← hgp, ← hgq, e])
  refine Completion.false_of_labelling g hErange hE hCl hfar (by omega) H.card
    (by omega : 0 < 41) (by omega : 0 < 41) G.irrefl (fun i hi => ?_) H.no4 H.no8
    H.diam href
  rw [Completion.degOf_two_gen p q 4 5 i hpq]
  split_ifs with h1 h2
  · rw [h1, hgp, H.dh]
  · rw [h2, hgq, H.dk]
  · exact H.cubic _ (fun e => h1 (inj hi hp (e.trans hgp.symm)))
      (fun e => h2 (inj hi hq (e.trans hgq.symm)))

theorem false_of_chart_labels_init0_swap (g : ℕ → V) {E : List (ℕ × ℕ)} {cl : List ℕ}
    (hErange : ∀ e ∈ E, e.1 < 41 ∧ e.2 < 41) (hE : ∀ e ∈ E, G.Adj (g e.1) (g e.2))
    (hCl : ∀ i ∈ cl, ∀ w, G.Adj (g i) w → ∃ j, ((i, j) ∈ E ∨ (j, i) ∈ E) ∧ w = g j)
    (hfar : ∀ i < 41, i ∉ cl → 4 ≤ G.dist (g 0) (g i)) {p q : ℕ} (hp : p < 41) (hq : q < 41)
    (hgp : g p = h) (hgq : g q = k)
    (href : Completion.Refuted 41 [(q, 5), (p, 4)] (Completion.init 41 E cl 0 0)) : False := by
  have hb := Completion.bijective_of_labelling g hErange hCl hfar (by omega) H.diam H.card
  have inj : ∀ {i j}, i < 41 → j < 41 → g i = g j → i = j := fun {i j} hi hj e =>
    congrArg Fin.val (hb.1 (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) e)
  have hqp : q ≠ p := fun e => H.ne (by rw [← hgp, ← hgq, e])
  refine Completion.false_of_labelling g hErange hE hCl hfar (by omega) H.card
    (by omega : 0 < 41) (by omega : 0 < 41) G.irrefl (fun i hi => ?_) H.no4 H.no8
    H.diam href
  rw [Completion.degOf_two_gen q p 5 4 i hqp]
  split_ifs with h1 h2
  · rw [h1, hgq, H.dk]
  · rw [h2, hgp, H.dh]
  · exact H.cubic _ (fun e => h2 (inj hi hp (e.trans hgp.symm)))
      (fun e => h1 (inj hi hq (e.trans hgq.symm)))

/-! ### Shared `C₈`, fold-surplus, and disjoint-fold lemmas -/

/-- Two vertex-disjoint rim folds in the same branch of `IsTree G x f` always close a `C₈`. -/
theorem no_disjoint_folds_tree {x : V} {f : ℕ → V} (hT : IsTree G x f)
    {r₁ r₂ : V} (dr₁ : G.dist x r₁ = 4) (dr₂ : G.dist x r₂ = 4) (hr12 : r₁ ≠ r₂)
    {u₁ v₁ u₂ v₂ : ℕ} (h1 : (u₁, v₁) ∈ validFolds) (h2 : (u₂, v₂) ∈ validFolds)
    (hanc : anc u₁ = anc u₂)
    (hd1 : u₁ ≠ u₂) (hd2 : u₁ ≠ v₂) (hd3 : v₁ ≠ u₂) (hd4 : v₁ ≠ v₂)
    (au₁ : G.Adj r₁ (f u₁)) (av₁ : G.Adj r₁ (f v₁))
    (au₂ : G.Adj r₂ (f u₂)) (av₂ : G.Adj r₂ (f v₂)) : False := by
  have hpars : ∀ p ∈ validFolds, ∀ q ∈ validFolds, anc p.1 = anc q.1 →
      p.1 ≠ q.1 → p.1 ≠ q.2 → p.2 ≠ q.1 → p.2 ≠ q.2 →
      par p.1 = par q.1 ∧ par p.2 = par q.2 ∧ par p.1 ≠ par p.2 ∧
      10 ≤ p.1 ∧ p.1 < 22 ∧ 10 ≤ p.2 ∧ p.2 < 22 ∧ 10 ≤ q.1 ∧ q.1 < 22 ∧ 10 ≤ q.2 ∧ q.2 < 22 := by
    decide +kernel
  obtain ⟨hp1, hp2, hpne, hu1a, hu1b, hv1a, hv1b, hu2a, hu2b, hv2a, hv2b⟩ :=
    hpars (u₁, v₁) h1 (u₂, v₂) h2 hanc hd1 hd2 hd3 hd4
  dsimp only at hp1 hp2 hpne hu1a hu1b hv1a hv1b hu2a hu2b hv2a hv2b
  have hne1 : u₁ ≠ v₁ := (MixedHub43.validFolds_spec h1).2.1.ne
  have hne2 : u₂ ≠ v₂ := (MixedHub43.validFolds_spec h2).2.1.ne
  have du1 := (hT.dists_three hu1a hu1b).1
  have dv1 := (hT.dists_three hv1a hv1b).1
  have du2 := (hT.dists_three hu2a hu2b).1
  have dv2 := (hT.dists_three hv2a hv2b).1
  have dp1 := (hT.dists_three hu1a hu1b).2.1
  have dp2 := (hT.dists_three hv1a hv1b).2.1
  have ap1u1 : G.Adj (f (par u₁)) (f u₁) := (hT.path_three hu1a hu1b).2.2
  have ap2v1 : G.Adj (f (par v₁)) (f v₁) := (hT.path_three hv1a hv1b).2.2
  have ap1u2 : G.Adj (f (par u₁)) (f u₂) := hp1 ▸ (hT.path_three hu2a hu2b).2.2
  have ap2v2 : G.Adj (f (par v₁)) (f v₂) := hp2 ▸ (hT.path_three hv2a hv2b).2.2
  have np12 : f (par u₁) ≠ f (par v₁) := fun e =>
    hpne (hT.inj _ (by have := par_lt_ten u₁ hu1b; omega) _ (by have := par_lt_ten v₁ hv1b; omega) e)
  have nu1v1 : f u₁ ≠ f v₁ := fun e => hne1 (hT.inj u₁ hu1b v₁ hv1b e)
  have nu1u2 : f u₁ ≠ f u₂ := fun e => hd1 (hT.inj u₁ hu1b u₂ hu2b e)
  have nu1v2 : f u₁ ≠ f v₂ := fun e => hd2 (hT.inj u₁ hu1b v₂ hv2b e)
  have nv1u2 : f v₁ ≠ f u₂ := fun e => hd3 (hT.inj v₁ hv1b u₂ hu2b e)
  have nv1v2 : f v₁ ≠ f v₂ := fun e => hd4 (hT.inj v₁ hv1b v₂ hv2b e)
  have nv2u2 : f v₂ ≠ f u₂ := fun e => hne2 (hT.inj u₂ hu2b v₂ hv2b e.symm)
  exact H.no8 (hasCycleOfLength_eight ap1u1 au₁.symm av₁ ap2v1.symm ap2v2 av₂.symm au₂ ap1u2.symm
    (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨⟨ne_of_apply_ne (G.dist x) (by omega), ne_of_apply_ne (G.dist x) (by omega),
        ne_of_apply_ne (G.dist x) (by omega), np12, ne_of_apply_ne (G.dist x) (by omega),
        ne_of_apply_ne (G.dist x) (by omega), ne_of_apply_ne (G.dist x) (by omega)⟩,
        ⟨ne_of_apply_ne (G.dist x) (by omega), nu1v1, ne_of_apply_ne (G.dist x) (by omega),
        nu1v2, ne_of_apply_ne (G.dist x) (by omega), nu1u2⟩,
        ⟨ne_of_apply_ne (G.dist x) (by omega), ne_of_apply_ne (G.dist x) (by omega),
        ne_of_apply_ne (G.dist x) (by omega), hr12, ne_of_apply_ne (G.dist x) (by omega)⟩,
        ⟨ne_of_apply_ne (G.dist x) (by omega), nv1v2, ne_of_apply_ne (G.dist x) (by omega), nv1u2⟩,
        ⟨ne_of_apply_ne (G.dist x) (by omega), ne_of_apply_ne (G.dist x) (by omega), ne_of_apply_ne (G.dist x) (by omega)⟩,
        ⟨ne_of_apply_ne (G.dist x) (by omega), nv2u2⟩,
        ne_of_apply_ne (G.dist x) (by omega), ⟨not_false, List.nodup_nil⟩⟩))

/-- Two vertex-disjoint rim folds in the same branch of `IsMTree G x f` always close a `C₈`. -/
theorem no_disjoint_folds_mtree {x : V} {f : ℕ → V} (hM : IsMTree G x f)
    {r₁ r₂ : V} (dr₁ : G.dist x r₁ = 4) (dr₂ : G.dist x r₂ = 4) (hr12 : r₁ ≠ r₂)
    {u₁ v₁ u₂ v₂ : ℕ} (h1 : (u₁, v₁) ∈ validMFolds) (h2 : (u₂, v₂) ∈ validMFolds)
    (hanc : manc u₁ = manc u₂)
    (hd1 : u₁ ≠ u₂) (hd2 : u₁ ≠ v₂) (hd3 : v₁ ≠ u₂) (hd4 : v₁ ≠ v₂)
    (au₁ : G.Adj r₁ (f u₁)) (av₁ : G.Adj r₁ (f v₁))
    (au₂ : G.Adj r₂ (f u₂)) (av₂ : G.Adj r₂ (f v₂)) : False := by
  have hpars : ∀ p ∈ validMFolds, ∀ q ∈ validMFolds, manc p.1 = manc q.1 →
      p.1 ≠ q.1 → p.1 ≠ q.2 → p.2 ≠ q.1 → p.2 ≠ q.2 →
      mpar p.1 = mpar q.1 ∧ mpar p.2 = mpar q.2 ∧ mpar p.1 ≠ mpar p.2 ∧
      11 ≤ p.1 ∧ p.1 < 21 ∧ 11 ≤ p.2 ∧ p.2 < 21 ∧ 11 ≤ q.1 ∧ q.1 < 21 ∧ 11 ≤ q.2 ∧ q.2 < 21 ∧
      mpar p.1 < 10 ∧ mpar p.2 < 10 := by
    decide +kernel
  obtain ⟨hp1, hp2, hpne, hu1a, hu1b, hv1a, hv1b, hu2a, hu2b, hv2a, hv2b, hlt1, hlt2⟩ :=
    hpars (u₁, v₁) h1 (u₂, v₂) h2 hanc hd1 hd2 hd3 hd4
  dsimp only at hp1 hp2 hpne hu1a hu1b hv1a hv1b hu2a hu2b hv2a hv2b hlt1 hlt2
  have hne1 : u₁ ≠ v₁ := (MixedHub43.validMFolds_spec h1).2.1.ne
  have hne2 : u₂ ≠ v₂ := (MixedHub43.validMFolds_spec h2).2.1.ne
  have du1 := hM.dist_three (by omega) hu1b
  have dv1 := hM.dist_three (by omega) hv1b
  have du2 := hM.dist_three (by omega) hu2b
  have dv2 := hM.dist_three (by omega) hv2b
  have dp1 := hM.dist_par hu1a hu1b
  have dp2 := hM.dist_par hv1a hv1b
  have ap1u1 : G.Adj (f (mpar u₁)) (f u₁) := hM.adj u₁ (by omega) hu1b
  have ap2v1 : G.Adj (f (mpar v₁)) (f v₁) := hM.adj v₁ (by omega) hv1b
  have ap1u2 : G.Adj (f (mpar u₁)) (f u₂) := hp1 ▸ hM.adj u₂ (by omega) hu2b
  have ap2v2 : G.Adj (f (mpar v₁)) (f v₂) := hp2 ▸ hM.adj v₂ (by omega) hv2b
  have np12 : f (mpar u₁) ≠ f (mpar v₁) := fun e =>
    hpne (hM.inj _ (by omega) _ (by omega) e)
  have nu1v1 : f u₁ ≠ f v₁ := fun e => hne1 (hM.inj u₁ hu1b v₁ hv1b e)
  have nu1u2 : f u₁ ≠ f u₂ := fun e => hd1 (hM.inj u₁ hu1b u₂ hu2b e)
  have nu1v2 : f u₁ ≠ f v₂ := fun e => hd2 (hM.inj u₁ hu1b v₂ hv2b e)
  have nv1u2 : f v₁ ≠ f u₂ := fun e => hd3 (hM.inj v₁ hv1b u₂ hu2b e)
  have nv1v2 : f v₁ ≠ f v₂ := fun e => hd4 (hM.inj v₁ hv1b v₂ hv2b e)
  have nv2u2 : f v₂ ≠ f u₂ := fun e => hne2 (hM.inj u₂ hu2b v₂ hv2b e.symm)
  exact H.no8 (hasCycleOfLength_eight ap1u1 au₁.symm av₁ ap2v1.symm ap2v2 av₂.symm au₂ ap1u2.symm
    (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨⟨ne_of_apply_ne (G.dist x) (by omega), ne_of_apply_ne (G.dist x) (by omega),
        ne_of_apply_ne (G.dist x) (by omega), np12, ne_of_apply_ne (G.dist x) (by omega),
        ne_of_apply_ne (G.dist x) (by omega), ne_of_apply_ne (G.dist x) (by omega)⟩,
        ⟨ne_of_apply_ne (G.dist x) (by omega), nu1v1, ne_of_apply_ne (G.dist x) (by omega),
        nu1v2, ne_of_apply_ne (G.dist x) (by omega), nu1u2⟩,
        ⟨ne_of_apply_ne (G.dist x) (by omega), ne_of_apply_ne (G.dist x) (by omega),
        ne_of_apply_ne (G.dist x) (by omega), hr12, ne_of_apply_ne (G.dist x) (by omega)⟩,
        ⟨ne_of_apply_ne (G.dist x) (by omega), nv1v2, ne_of_apply_ne (G.dist x) (by omega), nv1u2⟩,
        ⟨ne_of_apply_ne (G.dist x) (by omega), ne_of_apply_ne (G.dist x) (by omega), ne_of_apply_ne (G.dist x) (by omega)⟩,
        ⟨ne_of_apply_ne (G.dist x) (by omega), nv2u2⟩,
        ne_of_apply_ne (G.dist x) (by omega), ⟨not_false, List.nodup_nil⟩⟩))

/-- The extracted fold list of `IsTree` never has disjoint same-branch folds. -/
theorem hasDisjointFoldsTree_eq_false {x : V} {f : ℕ → V} (hT : IsTree G x f)
    {rlist : List (V × ℕ × ℕ)} (hr_nd : (rlist.map Prod.fst).Nodup)
    (hr_v : ∀ t ∈ rlist, G.dist x t.1 = 4 ∧ t.2 ∈ validFolds ∧
      G.Adj t.1 (f t.2.1) ∧ G.Adj t.1 (f t.2.2)) :
    hasDisjointFoldsTree (rlist.map Prod.snd) = false := by
  by_contra h
  simp only [Bool.not_eq_false, hasDisjointFoldsTree, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq, bne_iff_ne] at h
  obtain ⟨e₁, he₁, e₂, he₂, ⟨⟨⟨⟨hanc, hd1⟩, hd2⟩, hd3⟩, hd4⟩⟩ := h
  obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp he₁
  obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp he₂
  have v1 := hr_v t₁ ht₁; have v2 := hr_v t₂ ht₂
  have hr12 : t₁.1 ≠ t₂.1 := by
    intro eq
    obtain ⟨i₁, hi₁, hti₁⟩ := List.getElem_of_mem ht₁
    obtain ⟨i₂, hi₂, hti₂⟩ := List.getElem_of_mem ht₂
    have heq_idx : i₁ = i₂ := (List.nodup_iff_injective_getElem.mp hr_nd)
      (a₁ := ⟨i₁, by simpa using hi₁⟩) (a₂ := ⟨i₂, by simpa using hi₂⟩)
      (by simp [hti₁, hti₂, eq]) |> congrArg Fin.val
    have hge : rlist[i₁] = rlist[i₂] := by congr 1
    have ht12 : t₁ = t₂ := hti₁.symm.trans (hge.trans hti₂)
    exact hd1 (congrArg (fun t => t.2.1) ht12)
  exact H.no_disjoint_folds_tree hT v1.1 v2.1 hr12 v1.2.1 v2.2.1 hanc hd1 hd2 hd3 hd4
    v1.2.2.1 v1.2.2.2 v2.2.2.1 v2.2.2.2

/-- The extracted fold list of `IsMTree` never has disjoint same-branch folds. -/
theorem hasDisjointFoldsMTree_eq_false {x : V} {f : ℕ → V} (hM : IsMTree G x f)
    {rlist : List (V × ℕ × ℕ)} (hr_nd : (rlist.map Prod.fst).Nodup)
    (hr_v : ∀ t ∈ rlist, G.dist x t.1 = 4 ∧ t.2 ∈ validMFolds ∧
      G.Adj t.1 (f t.2.1) ∧ G.Adj t.1 (f t.2.2)) :
    hasDisjointFoldsMTree (rlist.map Prod.snd) = false := by
  by_contra h
  simp only [Bool.not_eq_false, hasDisjointFoldsMTree, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq, bne_iff_ne] at h
  obtain ⟨e₁, he₁, e₂, he₂, ⟨⟨⟨⟨hanc, hd1⟩, hd2⟩, hd3⟩, hd4⟩⟩ := h
  obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp he₁
  obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp he₂
  have v1 := hr_v t₁ ht₁; have v2 := hr_v t₂ ht₂
  have hr12 : t₁.1 ≠ t₂.1 := by
    intro eq
    obtain ⟨i₁, hi₁, hti₁⟩ := List.getElem_of_mem ht₁
    obtain ⟨i₂, hi₂, hti₂⟩ := List.getElem_of_mem ht₂
    have heq_idx : i₁ = i₂ := (List.nodup_iff_injective_getElem.mp hr_nd)
      (a₁ := ⟨i₁, by simpa using hi₁⟩) (a₂ := ⟨i₂, by simpa using hi₂⟩)
      (by simp [hti₁, hti₂, eq]) |> congrArg Fin.val
    have hge : rlist[i₁] = rlist[i₂] := by congr 1
    have ht12 : t₁ = t₂ := hti₁.symm.trans (hge.trans hti₂)
    exact hd1 (congrArg (fun t => t.2.1) ht12)
  exact H.no_disjoint_folds_mtree hM v1.1 v2.1 hr12 v1.2.1 v2.2.1 hanc hd1 hd2 hd3 hd4
    v1.2.2.1 v1.2.2.2 v2.2.2.1 v2.2.2.2

omit H [Fintype V] [DecidableRel G.Adj] in
/-- Any sublist of `validFolds` with no disjoint same-branch folds has at most `2` folds per branch. -/
theorem foldCountTree_le_two {fs : List (ℕ × ℕ)} (hsub : fs.Sublist validFolds)
    (hnd : hasDisjointFoldsTree fs = false) (b : ℕ) : foldCountTree fs b ≤ 2 := by
  by_contra hgt
  have h3 : 3 ≤ (fs.filter fun f => anc f.1 == b).length := by unfold foldCountTree at hgt; omega
  have hsub_b : (fs.filter fun f => anc f.1 == b).Sublist (validFolds.filter fun f => anc f.1 == b) :=
    hsub.filter _
  have hfin : ∀ br ∈ [1, 2, 3], ∀ xs ∈ (validFolds.filter fun f => anc f.1 == br).sublists,
      3 ≤ xs.length → hasDisjointFoldsTree xs = true := by decide +kernel
  have hbr : b ∈ [1, 2, 3] := by
    obtain ⟨e, he⟩ := List.exists_mem_of_length_pos (by omega : 0 < (fs.filter fun f => anc f.1 == b).length)
    rw [List.mem_filter, beq_iff_eq] at he
    have hv := MixedHub43.validFolds_spec (hsub.subset he.1)
    have ha := anc_of_three e.1 (by omega) hv.1
    simp; omega
  have htrue := hfin b hbr _ (List.mem_sublists.mpr hsub_b) h3
  have hmono : hasDisjointFoldsTree (fs.filter fun f => anc f.1 == b) = true →
      hasDisjointFoldsTree fs = true := by
    intro ht
    simp only [hasDisjointFoldsTree, List.any_eq_true] at ht ⊢
    obtain ⟨f1, hf1, f2, hf2, hp⟩ := ht
    exact ⟨f1, (List.mem_filter.mp hf1).1, f2, (List.mem_filter.mp hf2).1, hp⟩
  rw [hmono htrue] at hnd; cases hnd

omit H [Fintype V] [DecidableRel G.Adj] in
/-- Any sublist of `validMFolds` with no disjoint same-branch folds has at most `2` folds per branch. -/
theorem foldCountMTree_le_two {fs : List (ℕ × ℕ)} (hsub : fs.Sublist validMFolds)
    (hnd : hasDisjointFoldsMTree fs = false) (b : ℕ) : foldCountMTree fs b ≤ 2 := by
  by_contra hgt
  have h3 : 3 ≤ (fs.filter fun f => manc f.1 == b).length := by unfold foldCountMTree at hgt; omega
  have hsub_b : (fs.filter fun f => manc f.1 == b).Sublist (validMFolds.filter fun f => manc f.1 == b) :=
    hsub.filter _
  have hfin : ∀ br ∈ [1, 2, 3], ∀ xs ∈ (validMFolds.filter fun f => manc f.1 == br).sublists,
      3 ≤ xs.length → hasDisjointFoldsMTree xs = true := by decide +kernel
  have hbr : b ∈ [1, 2, 3] := by
    obtain ⟨e, he⟩ := List.exists_mem_of_length_pos (by omega : 0 < (fs.filter fun f => manc f.1 == b).length)
    rw [List.mem_filter, beq_iff_eq] at he
    have hv := MixedHub43.validMFolds_spec (hsub.subset he.1)
    have hanc_rng : ∀ u ∈ List.range 21, 11 ≤ u → manc u ∈ [1, 2, 3] := by decide
    have := hanc_rng e.1 (List.mem_range.mpr (by omega)) hv.1
    rwa [he.2] at this
  have htrue := hfin b hbr _ (List.mem_sublists.mpr hsub_b) h3
  have hmono : hasDisjointFoldsMTree (fs.filter fun f => manc f.1 == b) = true →
      hasDisjointFoldsMTree fs = true := by
    intro ht
    simp only [hasDisjointFoldsMTree, List.any_eq_true] at ht ⊢
    obtain ⟨f1, hf1, f2, hf2, hp⟩ := ht
    exact ⟨f1, (List.mem_filter.mp hf1).1, f2, (List.mem_filter.mp hf2).1, hp⟩
  rw [hmono htrue] at hnd; cases hnd

theorem no_both_see_l3_tree {x : V} {f : ℕ → V} (hT : IsTree G x f)
    (h1 : horiz G x 1 = 0) (h2 : horiz G x 2 = 0)
    {b₁ b₂ lu : ℕ} (hb₁ : 0 < b₁) (hb₁' : b₁ < 4) (hb₂ : 0 < b₂) (hb₂' : b₂ < 4)
    (hbb : b₁ ≠ b₂) (hlu : 10 ≤ lu) (hlu' : lu < 22) (ha1 : anc lu ≠ b₁) (ha2 : anc lu ≠ b₂)
    (d1 : G.dist (f b₁) (f lu) = 3) (d2 : G.dist (f b₂) (f lu) = 3) : False := by
  have hc := H.conn
  obtain ⟨u₁, hu₁, hu₁', hau₁, h1u⟩ :=
    exists_horiz_of_dist_three hc hT h1 h2 hb₁ hb₁' hlu hlu' d1
  obtain ⟨u₂, hu₂, hu₂', hau₂, h2u⟩ :=
    exists_horiz_of_dist_three hc hT h1 h2 hb₂ hb₂' hlu hlu' d2
  obtain ⟨hdu1, hdp1, hda1⟩ := hT.dists_three hu₁ hu₁'
  obtain ⟨hdu2, hdp2, hda2⟩ := hT.dists_three hu₂ hu₂'
  obtain ⟨hdlu, -, -⟩ := hT.dists_three hlu hlu'
  obtain ⟨xa1, ap1, au1⟩ := hT.path_three hu₁ hu₁'
  obtain ⟨xa2, ap2, au2⟩ := hT.path_three hu₂ hu₂'
  have dx : G.dist x x = 0 := SimpleGraph.dist_self
  have h12 : f (anc u₁) ≠ f (anc u₂) := fun e => by have := hT.inj _ (by omega) _ (by omega) e; omega
  have hp12 : f (par u₁) ≠ f (par u₂) := fun e => by
    have hp1 := (anc_of_three u₁ hu₁' hu₁).2.2.2.2.1
    have hp2 := (anc_of_three u₂ hu₂' hu₂).2.2.2.2.1
    have heq := hT.inj _ (by omega) _ (by omega) e
    have hpa := par_par_eq_anc u₁ hu₁' hu₁
    have hpb := par_par_eq_anc u₂ hu₂' hu₂
    rw [heq] at hpa; omega
  have nu12 : f u₁ ≠ f u₂ := fun e => by have := hT.inj u₁ hu₁' u₂ hu₂' e; rw [this] at hau₁; omega
  have nu1l : f u₁ ≠ f lu := fun e => by have := hT.inj u₁ hu₁' lu hlu' e; rw [this] at hau₁; omega
  have nu2l : f u₂ ≠ f lu := fun e => by have := hT.inj u₂ hu₂' lu hlu' e; rw [this] at hau₂; omega
  exact H.no8 (hasCycleOfLength_eight xa1 ap1 au1 h1u h2u.symm au2.symm ap2.symm xa2.symm
    (by nodup_by neq_at (G.dist x)))

theorem no_both_see_rim_tree {x : V} {f : ℕ → V} (hT : IsTree G x f)
    (b2 : surplus G x 2 = 0) (b3 : surplus G x 3 = 0)
    {b₁ b₂ : ℕ} (hb₁ : 0 < b₁) (hb₁' : b₁ < 4) (hb₂ : 0 < b₂) (hb₂' : b₂ < 4) (hbb : b₁ ≠ b₂)
    {w : V} (dw : G.dist x w = 4)
    (d1 : G.dist (f b₁) w = 3) (d2 : G.dist (f b₂) w = 3) : False := by
  have hc := H.conn
  have df1 : G.dist x (f b₁) = 1 := by rw [hT.dist b₁ (by omega)]; interval_cases b₁ <;> decide
  have df2 : G.dist x (f b₂) = 1 := by rw [hT.dist b₂ (by omega)]; interval_cases b₂ <;> decide
  have ax1 : G.Adj x (f b₁) := by
    have h := hT.adj b₁ hb₁ (by omega); have hp : par b₁ = 0 := by interval_cases b₁ <;> decide
    rwa [hp, hT.root] at h
  have ax2 : G.Adj x (f b₂) := by
    have h := hT.adj b₂ hb₂ (by omega); have hp : par b₂ = 0 := by interval_cases b₂ <;> decide
    rwa [hp, hT.root] at h
  obtain ⟨p₁, q₁, hp₁, hq₁, hw₁, dp₁, dq₁⟩ := dist_three_step_layer4 hc df1 dw d1
  obtain ⟨p₂, q₂, hp₂, hq₂, hw₂, dp₂, dq₂⟩ := dist_three_step_layer4 hc df2 dw d2
  have h12 : f b₁ ≠ f b₂ := fun e => hbb (hT.inj b₁ (by omega) b₂ (by omega) e)
  have hp12 : p₁ ≠ p₂ := ne_of_parent_ne rfl b2 dp₁ df1 df2 hp₁ hp₂ h12
  have hq12 : q₁ ≠ q₂ := ne_of_parent_ne rfl b3 dq₁ dp₁ dp₂ hq₁ hq₂ hp12
  have dx : G.dist x x = 0 := SimpleGraph.dist_self
  exact H.no8 (hasCycleOfLength_eight ax1 hp₁ hq₁ hw₁ hw₂.symm hq₂.symm hp₂.symm ax2.symm
    (by nodup_by neq_at (G.dist x)))

theorem dist_ge_three_of_anc_ne {x : V} {f : ℕ → V} (hT : IsTree G x f)
    (h1 : horiz G x 1 = 0) {b lu : ℕ} (hb : 0 < b) (hb' : b < 4)
    (hlu : 10 ≤ lu) (hlu' : lu < 22) (hne : anc lu ≠ b) : 3 ≤ G.dist (f lu) (f b) := by
  have hc := H.conn
  have db : G.dist x (f b) = 1 := by rw [hT.dist b (by omega)]; interval_cases b <;> decide
  have dlu : G.dist x (f lu) = 3 := (hT.dists_three hlu hlu').1
  rw [SimpleGraph.dist_comm]
  by_contra hlt
  have hge2 : 2 ≤ G.dist (f b) (f lu) := by have := dist_le_dist_add hc x (f b) (f lu); omega
  have hd2 : G.dist (f b) (f lu) = 2 := by omega
  obtain ⟨p, hplu, hbp⟩ := exists_parent hc (f b) (by omega : 0 < G.dist (f b) (f lu))
  have hbp' : G.Adj (f b) p := SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
  have dxp : G.dist x p = 2 := by
    have t1 := dist_adj_le hc x hbp'; have t2 := dist_adj_le hc x hplu.symm
    have hp1 : G.dist x p ≠ 1 := fun e => not_adj_of_horiz_eq_zero h1 db e hbp'; omega
  have hp_eq : p = f (par lu) := hT.up lu hlu hlu' p hplu.symm dxp
  subst hp_eq
  have hlt10 : par lu < 10 := par_lt_ten lu hlu'
  obtain ⟨j, hj, hmj, heqb⟩ := hT.nbr (par lu) hlt10 (f b) hbp'.symm
  have hj_eq : j = b := hT.inj j hj b (by omega) heqb.symm
  rw [hj_eq] at hmj
  rcases hmj with ⟨h, -⟩ | ⟨h, -⟩
  · rw [par_par_eq_anc lu hlu' hlu] at h; exact hne h.symm
  · have := lay_par b (by omega) hb
    have hdb : chartLayer b = 1 := by interval_cases b <;> decide
    have hp4 : 4 ≤ par lu := (anc_of_three lu hlu' hlu).2.2.2.1
    have h23 := lay_two_three (par lu) (by omega) hp4
    rw [← h] at h23; omega

theorem fold_contrib_tree {x : V} {f : ℕ → V} (hT : IsTree G x f)
    (b2 : surplus G x 2 = 0) (b3 : surplus G x 3 = 0)
    {r : V} (dr : G.dist x r = 4) {u v : ℕ}
    (hu : 10 ≤ u) (huv : u < v) (hv : v < 22)
    (aru : G.Adj r (f u)) (arv : G.Adj r (f v)) :
    G.dist (f (anc u)) r = 3 ∧ 2 ≤ nbrAt G (f (anc u)) r 2 := by
  have hc := H.conn
  have nuv : f u ≠ f v := fun e => by have := hT.inj u (by omega) v hv e; omega
  obtain ⟨y, hy, hyr, dyu, dyv⟩ := fold hc b2 H.no8 dr
    (hT.dists_three hu (by omega)).1 (hT.dists_three (by omega) hv).1 nuv aru.symm arv.symm
  have ey : y = f (anc u) :=
    eq_of_dist_le_two hc b2 b3 (SimpleGraph.dist_eq_one_iff_adj.mpr hy)
      (hT.dists_three hu (by omega)).2.2 (hT.dists_three hu (by omega)).1
      (by omega) (by rw [hT.dist_anc hc hu (by omega)])
  subst ey
  exact ⟨hyr, two_le_nbrAt dyu dyv aru arv nuv⟩

theorem one_le_surplus_of_fold {x : V} {f : ℕ → V} (hT : IsTree G x f)
    (b2 : surplus G x 2 = 0) (b3 : surplus G x 3 = 0)
    {r : V} (dr : G.dist x r = 4) {u v : ℕ}
    (hu : 10 ≤ u) (huv : u < v) (hv : v < 22)
    (aru : G.Adj r (f u)) (arv : G.Adj r (f v)) : 1 ≤ surplus G (f (anc u)) 3 := by
  obtain ⟨hyr, h2⟩ := H.fold_contrib_tree hT b2 b3 dr hu huv hv aru arv
  have hle := sub_one_le_surplus (G := G) (y := f (anc u)) (i := 2) (j := 3) rfl hyr
  omega

/-- Two distinct rim folds in branch `b` of `IsTree G x f` give `2 ≤ surplus G (f b) 3`. -/
theorem two_le_surplus_of_two_folds {x : V} {f : ℕ → V} (hT : IsTree G x f)
    (b2 : surplus G x 2 = 0) (b3 : surplus G x 3 = 0)
    {r₁ r₂ : V} (dr₁ : G.dist x r₁ = 4) (dr₂ : G.dist x r₂ = 4) (hr12 : r₁ ≠ r₂)
    {u₁ v₁ u₂ v₂ : ℕ} (hu₁ : 10 ≤ u₁) (huv₁ : u₁ < v₁) (hv₁ : v₁ < 22)
    (hu₂ : 10 ≤ u₂) (huv₂ : u₂ < v₂) (hv₂ : v₂ < 22) (hanc : anc u₁ = anc u₂)
    (au₁ : G.Adj r₁ (f u₁)) (av₁ : G.Adj r₁ (f v₁))
    (au₂ : G.Adj r₂ (f u₂)) (av₂ : G.Adj r₂ (f v₂)) : 2 ≤ surplus G (f (anc u₁)) 3 := by
  classical
  obtain ⟨hyr1, h2_1⟩ := H.fold_contrib_tree hT b2 b3 dr₁ hu₁ huv₁ hv₁ au₁ av₁
  obtain ⟨hyr2, h2_2⟩ := H.fold_contrib_tree hT b2 b3 dr₂ hu₂ huv₂ hv₂ au₂ av₂
  rw [← hanc] at hyr2 h2_2
  have hsub : ({r₁, r₂} : Finset V) ⊆ layer G (f (anc u₁)) 3 := by
    intro w hw; simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact mem_layer.mpr ‹_›
  calc 2 ≤ (nbrAt G (f (anc u₁)) r₁ 2 - 1) + (nbrAt G (f (anc u₁)) r₂ 2 - 1) := by omega
    _ = ∑ r ∈ ({r₁, r₂} : Finset V), (nbrAt G (f (anc u₁)) r 2 - 1) :=
        (sum_pair (f := fun r => nbrAt G (f (anc u₁)) r 2 - 1) hr12).symm
    _ ≤ surplus G (f (anc u₁)) 3 := sum_le_sum_of_subset hsub

/-- At a W-root with `t(x) = 0`, any branch containing a rim fold has `horiz₂(f b) = 0` (so no
layer-3 horizontal edge inside branch `b`!). -/
theorem no_l3_edge_in_fold_branch_t0 {x : V} {f : ℕ → V} (hT : IsTree G x f)
    (hxh : G.dist x h = 4) (hxk : G.dist x k = 4)
    (b2 : surplus G x 2 = 0) (b3 : surplus G x 3 = 0)
    {r : V} (dr : G.dist x r = 4) {u v : ℕ}
    (hu : 10 ≤ u) (huv : u < v) (hv : v < 22)
    (aru : G.Adj r (f u)) (arv : G.Adj r (f v))
    {a b : ℕ} (ha : 10 ≤ a) (hab : a < b) (hb : b < 22)
    (haa : anc a = anc u) (hbb : anc b = anc u) (hadj : G.Adj (f a) (f b)) : False := by
  have hc := H.conn
  have ha1 := (hT.path_three hu (by omega)).1
  have wh : 3 ≤ G.dist h (f (anc u)) := by
    have t := dist_le_dist_add hc x (f (anc u)) h
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr ha1] at t; rw [SimpleGraph.dist_comm (u := h)]; omega
  have wk : 3 ≤ G.dist k (f (anc u)) := by
    have t := dist_le_dist_add hc x (f (anc u)) k
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr ha1] at t; rw [SimpleGraph.dist_comm (u := k)]; omega
  have hs := H.one_le_surplus_of_fold hT b2 b3 dr hu huv hv aru arv
  have hid := H.identity wh wk
  have hle := H.excess_le (f (anc u))
  obtain ⟨m2, hm2⟩ := even_horiz (G := G) (f (anc u)) 2
  have ha2z : horiz G (f (anc u)) 2 = 0 := by omega
  have da : G.dist (f (anc u)) (f a) = 2 := haa ▸ hT.dist_anc hc ha (by omega)
  have db : G.dist (f (anc u)) (f b) = 2 := hbb ▸ hT.dist_anc hc (by omega) hb
  exact not_adj_of_horiz_eq_zero ha2z da db hadj

/-- At a W-root with `t(x) = 0`, two rim folds in branch `b` force BOTH `h` and `k` to sit at
distance `3` from `f b` (i.e., `t(f b) = 3`). -/
theorem two_folds_force_t3_t0 {x : V} {f : ℕ → V} (hT : IsTree G x f)
    (hxh : G.dist x h = 4) (hxk : G.dist x k = 4)
    (b2 : surplus G x 2 = 0) (b3 : surplus G x 3 = 0)
    {r₁ r₂ : V} (dr₁ : G.dist x r₁ = 4) (dr₂ : G.dist x r₂ = 4) (hr12 : r₁ ≠ r₂)
    {u₁ v₁ u₂ v₂ : ℕ} (hu₁ : 10 ≤ u₁) (huv₁ : u₁ < v₁) (hv₁ : v₁ < 22)
    (hu₂ : 10 ≤ u₂) (huv₂ : u₂ < v₂) (hv₂ : v₂ < 22) (hanc : anc u₁ = anc u₂)
    (au₁ : G.Adj r₁ (f u₁)) (av₁ : G.Adj r₁ (f v₁))
    (au₂ : G.Adj r₂ (f u₂)) (av₂ : G.Adj r₂ (f v₂)) :
    G.dist (f (anc u₁)) h = 3 ∧ G.dist (f (anc u₁)) k = 3 := by
  have hc := H.conn
  have ha1 := (hT.path_three hu₁ (by omega)).1
  have wh : 3 ≤ G.dist h (f (anc u₁)) := by
    have t := dist_le_dist_add hc x (f (anc u₁)) h
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr ha1] at t; rw [SimpleGraph.dist_comm (u := h)]; omega
  have wk : 3 ≤ G.dist k (f (anc u₁)) := by
    have t := dist_le_dist_add hc x (f (anc u₁)) k
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr ha1] at t; rw [SimpleGraph.dist_comm (u := k)]; omega
  have hs := H.two_le_surplus_of_two_folds hT b2 b3 dr₁ dr₂ hr12 hu₁ huv₁ hv₁ hu₂ huv₂ hv₂ hanc au₁ av₁ au₂ av₂
  have hid := H.identity wh wk
  have hle := H.excess_le (f (anc u₁))
  have ht3 : ∑ w ∈ layer G (f (anc u₁)) 3, (G.degree w - 3) = 3 := by omega
  rw [H.excess_eq] at ht3
  constructor
  · by_contra hh; by_cases hk : G.dist (f (anc u₁)) k = 3 <;> simp [hh, hk] at ht3
  · by_contra hk; by_cases hh : G.dist (f (anc u₁)) h = 3 <;> simp [hh, hk] at ht3

/-! ### Step 2: `no_b3_eq_2_of_wedge` (analytical from `no_t0`) -/

/-- **Step 2 (`b₃ ≤ 1` at every W-edge root).** Assuming `no_t0`, any W-vertex `x` adjacent to
another W-vertex `y` has `surplus G x 3 ≤ 1`. -/
theorem no_b3_eq_2_of_wedge
    (no_t0 : ∀ w : V, H.IsW w → 1 ≤ ∑ u ∈ layer G w 3, (G.degree u - 3))
    {x y : V} (hx : H.IsW x) (hy : H.IsW y) (hxy : G.Adj x y) :
    surplus G x 3 ≤ 1 := by
  by_contra hgt
  have hc := H.conn
  have hid := H.identity hx.1 hx.2
  have hle := H.excess_le x
  have hb3 : surplus G x 3 = 2 := by omega
  have ht3 : ∑ u ∈ layer G x 3, (G.degree u - 3) = 3 := by omega
  have h1z : horiz G x 1 = 0 := by omega
  have h2z : horiz G x 2 = 0 := by omega
  have h3z : horiz G x 3 = 0 := by omega
  rw [H.excess_eq x] at ht3
  have dxh : G.dist x h = 3 := by by_contra hh; by_cases hk : G.dist x k = 3 <;> simp [hh, hk] at ht3
  have dxk : G.dist x k = 3 := by by_contra hk; by_cases hh : G.dist x h = 3 <;> simp [hh, hk] at ht3
  have dxy : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxy
  have hno_see : ∀ z, G.dist x z = 3 → G.dist y z ≠ 3 := fun z dz d3 => by
    obtain ⟨p, q, _, hpq, hqz, dp, dq⟩ := dist_three_step_layer3 hc h1z dxy dz d3
    rcases dq with dq2 | dq3
    · exact not_adj_of_horiz_eq_zero h2z dp dq2 hpq
    · exact not_adj_of_horiz_eq_zero h3z dq3 dz hqz
  have hty := no_t0 y hy
  rw [H.excess_eq y] at hty
  simp [hno_see h dxh, hno_see k dxk] at hty

/-! ### Merged-tree fold-surplus and W-branch exclusions (for Steps 4a & 6) -/

/-- In `IsMTree G x f` with `horiz₁ = horiz₂ = b₂ = 0`, `f 6` contributes `≥ 1` to `surplus G (f 1) 3`,
and `f 4` contributes `≥ 1` to `surplus G (f 2) 3`. -/
theorem merged_core_surplus {x : V} {f : ℕ → V} (hM : IsMTree G x f)
    (h1 : horiz G x 1 = 0) (h2 : horiz G x 2 = 0) (b2 : surplus G x 2 = 0) :
    (G.dist (f 1) (f 6) = 3 ∧ 2 ≤ nbrAt G (f 1) (f 6) 2) ∧
    (G.dist (f 2) (f 4) = 3 ∧ 2 ≤ nbrAt G (f 2) (f 4) 2) := by
  have hc := H.conn
  have d1 : G.dist x (f 1) = 1 := hM.dist 1 (by decide)
  have d2 : G.dist x (f 2) = 1 := hM.dist 2 (by decide)
  have d4 : G.dist x (f 4) = 2 := hM.dist 4 (by decide)
  have d6 : G.dist x (f 6) = 2 := hM.dist 6 (by decide)
  have d10 : G.dist x (f 10) = 3 := hM.dist 10 (by decide)
  have ax1 : G.Adj x (f 1) := by have := hM.adj 1 (by decide) (by decide); change G.Adj (f 0) (f 1) at this; rwa [hM.root] at this
  have ax2 : G.Adj x (f 2) := by have := hM.adj 2 (by decide) (by decide); change G.Adj (f 0) (f 2) at this; rwa [hM.root] at this
  have a14 : G.Adj (f 1) (f 4) := hM.adj 4 (by decide) (by decide)
  have a26 : G.Adj (f 2) (f 6) := hM.adj 6 (by decide) (by decide)
  have a410 : G.Adj (f 4) (f 10) := hM.adj 10 (by decide) (by decide)
  have a610 : G.Adj (f 6) (f 10) := hM.adj₂
  have aux : ∀ (u v pu pv : V),
      G.dist x u = 1 → G.dist x v = 1 → G.dist x pu = 2 → G.dist x pv = 2 →
      u ≠ v → G.Adj x u → G.Adj x v → G.Adj u pu → G.Adj v pv →
      G.Adj pu (f 10) → G.Adj pv (f 10) →
      G.dist u pv = 3 ∧ 2 ≤ nbrAt G u pv 2 := by
    intro u v pu pv du dv dpu dpv huv axu axv aup avp apu10 apv10
    have duv : G.dist u v = 2 := by
      have hle : G.dist u v ≤ 2 := by
        have := dist_le_dist_add hc u x v
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr axu.symm, SimpleGraph.dist_eq_one_iff_adj.mpr axv] at this; omega
      have hne0 : G.dist u v ≠ 0 := fun e => huv ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp e).resolve_right fun r => r (hc u v))
      have hne1 : G.dist u v ≠ 1 := fun e => not_adj_of_horiz_eq_zero h1 du dv (SimpleGraph.dist_eq_one_iff_adj.mp e)
      omega
    have du10 : G.dist u (f 10) = 2 := by
      have hge : 2 ≤ G.dist u (f 10) := by have := dist_le_dist_add hc x u (f 10); omega
      have hle : G.dist u (f 10) ≤ 2 := by
        have := dist_le_dist_add hc u pu (f 10)
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr aup, SimpleGraph.dist_eq_one_iff_adj.mpr apu10] at this; omega
      omega
    have dupv : G.dist u pv = 3 := by
      have hle : G.dist u pv ≤ 3 := by
        have := dist_le_dist_add hc u v pv
        rw [duv, SimpleGraph.dist_eq_one_iff_adj.mpr avp] at this; omega
      have hne0 : G.dist u pv ≠ 0 := fun e => by
        have := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp e).resolve_right fun r => r (hc u pv)
        subst this; omega
      have hne1 : G.dist u pv ≠ 1 := fun e => huv
        (eq_of_surplus_eq_zero rfl b2 dpv du dv (SimpleGraph.dist_eq_one_iff_adj.mp e) avp)
      have hne2 : G.dist u pv ≠ 2 := fun d2' => by
        obtain ⟨q, hqpv, duq⟩ := exists_parent hc u (by omega : 0 < G.dist u pv)
        have huq : G.Adj u q := SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
        have dxq : G.dist x q = 2 := by
          have t1 := dist_adj_le hc x huq; have t2 := dist_adj_le hc x hqpv.symm
          have hq0 : G.dist x q ≠ 0 := fun e => by
            have hx_eq := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp e).resolve_right fun r => r (hc x q)
            subst hx_eq; have := SimpleGraph.dist_eq_one_iff_adj.mpr hqpv; omega
          have hq1 : G.dist x q ≠ 1 := fun e => not_adj_of_horiz_eq_zero h1 du e huq
          have hq3 : G.dist x q ≠ 3 := fun e => by omega
          omega
        exact not_adj_of_horiz_eq_zero h2 dxq dpv hqpv
      omega
    have hne : v ≠ f 10 := fun e => by rw [e] at dv; omega
    exact ⟨dupv, two_le_nbrAt duv du10 avp.symm apv10 hne⟩
  have h12 : f 1 ≠ f 2 := fun e => by have := hM.inj 1 (by decide) 2 (by decide) e; omega
  exact ⟨aux (f 1) (f 2) (f 4) (f 6) d1 d2 d4 d6 h12 ax1 ax2 a14 a26 a410 a610,
         aux (f 2) (f 1) (f 6) (f 4) d2 d1 d6 d4 h12.symm ax2 ax1 a26 a14 a610 a410⟩

/-- In `IsMTree G x f`, a rim fold `r` with parents `(u, v) ∈ validMFolds` in branch `b = manc u`
satisfies `G.dist (f b) r = 3` and `2 ≤ nbrAt G (f b) r 2`. -/
theorem mfold_contrib {x : V} {f : ℕ → V} (hM : IsMTree G x f)
    {r : V} (dr : G.dist x r = 4) {u v : ℕ} (hf : (u, v) ∈ validMFolds)
    (aru : G.Adj r (f u)) (arv : G.Adj r (f v)) :
    G.dist (f (manc u)) r = 3 ∧ 2 ≤ nbrAt G (f (manc u)) r 2 := by
  have hc := H.conn
  obtain ⟨hu1, huv, hv2, hanc, _⟩ := MixedHub43.validMFolds_spec hf
  have hbr : 0 < manc u ∧ manc u < 4 := by
    have : ∀ k ∈ List.range 21, 11 ≤ k → 0 < manc k ∧ manc k < 4 := by decide
    exact this u (List.mem_range.mpr (by omega)) hu1
  have hmu : (mLabelMask u >>> (manc u - 1)) % 2 = 1 := by
    have : ∀ k ∈ List.range 21, 11 ≤ k → (mLabelMask k >>> (manc k - 1)) % 2 = 1 := by decide
    exact this u (List.mem_range.mpr (by omega)) hu1
  have hmv : (mLabelMask v >>> (manc u - 1)) % 2 = 1 := by
    rw [hanc]
    have : ∀ k ∈ List.range 21, 11 ≤ k → (mLabelMask k >>> (manc k - 1)) % 2 = 1 := by decide
    exact this v (List.mem_range.mpr hv2) (by omega)
  have du : G.dist (f (manc u)) (f u) = 2 := mtree_dist_eq_two_of_mask_one hc hM hbr.1 hbr.2 (by omega) (by omega) hmu
  have dv : G.dist (f (manc u)) (f v) = 2 := mtree_dist_eq_two_of_mask_one hc hM hbr.1 hbr.2 (by omega) hv2 hmv
  have db : G.dist x (f (manc u)) = 1 := by rw [hM.dist (manc u) (by omega)]; exact lay_one _ (by omega) hbr.1 hbr.2
  have drb : G.dist (f (manc u)) r = 3 := by
    have hge : 3 ≤ G.dist (f (manc u)) r := by have := dist_le_dist_add hc x (f (manc u)) r; omega
    have hle : G.dist (f (manc u)) r ≤ 3 := by
      have := dist_le_dist_add hc (f (manc u)) (f u) r
      rw [du, SimpleGraph.dist_eq_one_iff_adj.mpr aru.symm] at this; omega
    omega
  have nuv : f u ≠ f v := fun e => by have := hM.inj u (by omega) v hv2 e; omega
  exact ⟨drb, two_le_nbrAt du dv aru arv nuv⟩

/-- In `IsMTree G x f` with `horiz₁ = horiz₂ = b₂ = 0`, assuming `no_t0`, no rim fold can lie in a
W-branch `b ∈ {1, 2}` (since `f 6` or `f 4` already uses `b₃ = 1` at `f b`, so a fold gives `b₃ ≥ 2`,
contradicting `no_b3_eq_2_of_wedge`), and at most `1` rim fold can lie in a W-branch `3`. -/
theorem mfold_count_in_w_branch
    (no_t0 : ∀ w : V, H.IsW w → 1 ≤ ∑ u ∈ layer G w 3, (G.degree u - 3))
    {x : V} {f : ℕ → V} (hM : IsMTree G x f)
    (hx : H.IsW x) (h1 : horiz G x 1 = 0) (h2 : horiz G x 2 = 0) (b2 : surplus G x 2 = 0)
    {rlist : List (V × ℕ × ℕ)} (hr_nd : (rlist.map Prod.fst).Nodup)
    (hr_v : ∀ t ∈ rlist, G.dist x t.1 = 4 ∧ t.2 ∈ validMFolds ∧
      G.Adj t.1 (f t.2.1) ∧ G.Adj t.1 (f t.2.2))
    {b : ℕ} (hb : 0 < b) (hb' : b < 4) (hwb : H.IsW (f b)) :
    (b ≤ 2 → foldCountMTree (rlist.map Prod.snd) b = 0) ∧
    (foldCountMTree (rlist.map Prod.snd) b ≤ 1) := by
  classical
  have hxb : G.Adj x (f b) := by
    have db : G.dist x (f b) = 1 := by rw [hM.dist b (by omega)]; exact lay_one b (by omega) hb hb'
    exact SimpleGraph.dist_eq_one_iff_adj.mp db
  have hb3_le : surplus G (f b) 3 ≤ 1 := H.no_b3_eq_2_of_wedge no_t0 hwb hx hxb.symm
  have h12 : b ≤ 2 → foldCountMTree (rlist.map Prod.snd) b = 0 := by
    intro hb2
    by_contra hne
    have hpos : 0 < ((rlist.map Prod.snd).filter fun e => manc e.1 == b).length := by
      unfold foldCountMTree at hne; omega
    obtain ⟨e, he⟩ := List.exists_mem_of_length_pos hpos
    rw [List.mem_filter, beq_iff_eq] at he
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he.1
    have vt := hr_v t ht
    obtain ⟨dtr, h2r⟩ := H.mfold_contrib hM vt.1 vt.2.1 vt.2.2.1 vt.2.2.2
    rw [he.2] at dtr h2r
    have hcore := H.merged_core_surplus hM h1 h2 b2
    have h2ge : 2 ≤ surplus G (f b) 3 := by
      have b12 : b = 1 ∨ b = 2 := by omega
      rcases b12 with rfl | rfl
      · have hne_rf : f 6 ≠ t.1 := fun eq => by
          have d6 : G.dist x (f 6) = 2 := hM.dist 6 (by decide)
          rw [eq, vt.1] at d6; omega
        have hsub : ({f 6, t.1} : Finset V) ⊆ layer G (f 1) 3 := by
          intro w hw; simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl; exact mem_layer.mpr hcore.1.1; exact mem_layer.mpr dtr
        calc 2 ≤ (nbrAt G (f 1) (f 6) 2 - 1) + (nbrAt G (f 1) t.1 2 - 1) := by omega
          _ = ∑ r ∈ ({f 6, t.1} : Finset V), (nbrAt G (f 1) r 2 - 1) :=
              (sum_pair (f := fun r => nbrAt G (f 1) r 2 - 1) hne_rf).symm
          _ ≤ surplus G (f 1) 3 := sum_le_sum_of_subset hsub
      · have hne_rf : f 4 ≠ t.1 := fun eq => by
          have d4 : G.dist x (f 4) = 2 := hM.dist 4 (by decide)
          rw [eq, vt.1] at d4; omega
        have hsub : ({f 4, t.1} : Finset V) ⊆ layer G (f 2) 3 := by
          intro w hw; simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl; exact mem_layer.mpr hcore.2.1; exact mem_layer.mpr dtr
        calc 2 ≤ (nbrAt G (f 2) (f 4) 2 - 1) + (nbrAt G (f 2) t.1 2 - 1) := by omega
          _ = ∑ r ∈ ({f 4, t.1} : Finset V), (nbrAt G (f 2) r 2 - 1) :=
              (sum_pair (f := fun r => nbrAt G (f 2) r 2 - 1) hne_rf).symm
          _ ≤ surplus G (f 2) 3 := sum_le_sum_of_subset hsub
    omega
  refine ⟨h12, ?_⟩
  by_contra hgt
  have h2_len : 2 ≤ (rlist.filter fun t => manc t.2.1 == b).length := by
    have : foldCountMTree (rlist.map Prod.snd) b = (rlist.filter fun t => manc t.2.1 == b).length := by
      simp [foldCountMTree, List.filter_map, Function.comp_def]
    omega
  match hfl : rlist.filter fun t => manc t.2.1 == b, h2_len with
  | [], h => rw [hfl] at h; simp at h
  | [_], h => rw [hfl] at h; simp at h
  | t₁ :: t₂ :: rest, _ =>
    have hnd_sub : ((rlist.filter fun t => manc t.2.1 == b).map Prod.fst).Nodup :=
      hr_nd.sublist (List.filter_sublist.map Prod.fst)
    rw [hfl, List.map_cons, List.map_cons, List.nodup_cons] at hnd_sub
    have hr12 : t₁.1 ≠ t₂.1 := fun eq => hnd_sub.1 (by simp [eq])
    have ht1_m : t₁ ∈ rlist.filter fun t => manc t.2.1 == b := hfl ▸ by simp
    have ht2_m : t₂ ∈ rlist.filter fun t => manc t.2.1 == b := hfl ▸ by simp
    rw [List.mem_filter, beq_iff_eq] at ht1_m ht2_m
    have v1 := hr_v t₁ ht1_m.1; have v2 := hr_v t₂ ht2_m.1
    obtain ⟨d1, n1⟩ := H.mfold_contrib hM v1.1 v1.2.1 v1.2.2.1 v1.2.2.2
    obtain ⟨d2, n2⟩ := H.mfold_contrib hM v2.1 v2.2.1 v2.2.2.1 v2.2.2.2
    rw [ht1_m.2] at d1 n1; rw [ht2_m.2] at d2 n2
    have hsub : ({t₁.1, t₂.1} : Finset V) ⊆ layer G (f b) 3 := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> exact mem_layer.mpr ‹_›
    have hge2 : 2 ≤ surplus G (f b) 3 :=
      calc 2 ≤ (nbrAt G (f b) t₁.1 2 - 1) + (nbrAt G (f b) t₂.1 2 - 1) := by omega
        _ = ∑ r ∈ ({t₁.1, t₂.1} : Finset V), (nbrAt G (f b) r 2 - 1) :=
            (sum_pair (f := fun r => nbrAt G (f b) r 2 - 1) hr12).symm
        _ ≤ surplus G (f b) 3 := sum_le_sum_of_subset hsub
    omega

theorem no_l3_edge_in_w_branch
    (no_a2 : ∀ w : V, H.IsW w → horiz G w 2 = 0)
    {x : V} {f : ℕ → V} (hT : IsTree G x f)
    {u v : ℕ} (hu : 10 ≤ u) (huv : u < v) (hv : v < 22)
    (hanc : anc u = anc v) (huv_adj : G.Adj (f u) (f v))
    (hw : H.IsW (f (anc u))) : False := by
  have hc := H.conn
  have du : G.dist (f (anc u)) (f u) = 2 := hT.dist_anc hc hu (by omega)
  have dv : G.dist (f (anc u)) (f v) = 2 := hanc ▸ hT.dist_anc hc (by omega) hv
  exact not_adj_of_horiz_eq_zero (no_a2 (f (anc u)) hw) du dv huv_adj

theorem no_l3_edge_in_mtree_w_branch
    (no_a2 : ∀ w : V, H.IsW w → horiz G w 2 = 0)
    {x : V} {f : ℕ → V} (hM : IsMTree G x f)
    {b u v : ℕ} (hb : 0 < b) (hb' : b < 4)
    (hu : 10 ≤ u) (hu' : u < 21) (hv : 10 ≤ v) (hv' : v < 21)
    (hmu : (mLabelMask u >>> (b - 1)) % 2 = 1) (hmv : (mLabelMask v >>> (b - 1)) % 2 = 1)
    (huv_adj : G.Adj (f u) (f v)) (hwb : H.IsW (f b)) : False := by
  have hc := H.conn
  have du := mtree_dist_eq_two_of_mask_one hc hM hb hb' hu hu' hmu
  have dv := mtree_dist_eq_two_of_mask_one hc hM hb hb' hv hv' hmv
  exact not_adj_of_horiz_eq_zero (no_a2 (f b) hwb) du dv huv_adj

/-- In `IsTree G x f` with `horiz₁ = 0`, if branch `b` has `surplus G (f b) 3 = 0` and `lu` lies
outside branch `b` (`anc lu ≠ b`), then `f lu` has at most ONE layer-three neighbour in branch `b`. -/
theorem no_second_edge_to_l3_of_b3_zero {x : V} {f : ℕ → V} (hT : IsTree G x f)
    (h1 : horiz G x 1 = 0) {b lu u₁ u₂ : ℕ} (hb : 0 < b) (hb' : b < 4)
    (hlu : 10 ≤ lu) (hlu' : lu < 22) (hne_b : anc lu ≠ b)
    (hu₁ : 10 ≤ u₁) (hu₁' : u₁ < 22) (hu₂ : 10 ≤ u₂) (hu₂' : u₂ < 22)
    (ha₁ : anc u₁ = b) (ha₂ : anc u₂ = b) (hu12 : u₁ ≠ u₂)
    (adj₁ : G.Adj (f u₁) (f lu)) (adj₂ : G.Adj (f u₂) (f lu))
    (hb3 : surplus G (f b) 3 = 0) : False := by
  have hc := H.conn
  have d1 : G.dist (f b) (f u₁) = 2 := ha₁ ▸ hT.dist_anc hc hu₁ hu₁'
  have d2 : G.dist (f b) (f u₂) = 2 := ha₂ ▸ hT.dist_anc hc hu₂ hu₂'
  have dlu : G.dist (f b) (f lu) = 3 := by
    have hge : 3 ≤ G.dist (f b) (f lu) := by
      rw [SimpleGraph.dist_comm]; exact H.dist_ge_three_of_anc_ne hT h1 hb hb' hlu hlu' hne_b
    have hle : G.dist (f b) (f lu) ≤ 3 := by
      have := dist_le_dist_add hc (f b) (f u₁) (f lu)
      rw [d1, SimpleGraph.dist_eq_one_iff_adj.mpr adj₁] at this; omega
    omega
  have nu12 : f u₁ ≠ f u₂ := fun e => hu12 (hT.inj u₁ hu₁' u₂ hu₂' e)
  have h2 := two_le_nbrAt d1 d2 adj₁.symm adj₂.symm nu12
  have hle := sub_one_le_surplus (G := G) (y := f b) (i := 2) (j := 3) rfl dlu
  omega

/-! ### Analytical exclusions for Steps 5 & 7 (`no_t1_b3_eq_0`, `no_b3_t1_no_hor`, `no_t3_same_branch`) -/

theorem dist_h_eq_three_of_no_t0_no_t2
    (no_t0 : ∀ w : V, H.IsW w → 1 ≤ ∑ u ∈ layer G w 3, (G.degree u - 3))
    (no_t2 : ∀ w : V, H.IsW w → ∑ u ∈ layer G w 3, (G.degree u - 3) ≠ 2)
    {w : V} (hw : H.IsW w) : G.dist w h = 3 := by
  have h1 := no_t0 w hw
  have h2 := no_t2 w hw
  rw [H.excess_eq w] at h1 h2
  by_contra hne
  simp only [hne, ↓reduceIte, zero_add] at h1 h2
  split_ifs at h1 h2 <;> omega

theorem no_t1_b3_eq_0
    (no_t0 : ∀ w : V, H.IsW w → 1 ≤ ∑ u ∈ layer G w 3, (G.degree u - 3))
    (no_a2 : ∀ w : V, H.IsW w → horiz G w 2 = 0)
    (no_t2 : ∀ w : V, H.IsW w → ∑ u ∈ layer G w 3, (G.degree u - 3) ≠ 2)
    {x : V} (hx : H.IsW x)
    (hb3 : surplus G x 3 = 0) (ht1 : ∑ u ∈ layer G x 3, (G.degree u - 3) = 1) : False := by
  have hc := H.conn
  have ha2 := no_a2 x hx
  have h1z := H.horiz_one_eq_zero hx.1 hx.2
  have hb2 := H.surplus_two_eq_zero hx.1 hx.2
  rw [H.excess_eq x] at ht1
  have dxh : G.dist x h = 3 := by by_contra h'; by_cases hk : G.dist x k = 3 <;> simp [h', hk] at ht1
  have dxk : G.dist x k = 4 := by
    have le4 := H.diam.2 x k; have ne3 : G.dist x k ≠ 3 := by intro h'; simp [dxh, h'] at ht1
    have := hx.2; rw [SimpleGraph.dist_comm] at this; omega
  have hcub : ∀ {v}, G.dist x v ≤ 2 → G.degree v = 3 := fun {v} dv =>
    H.cubic v (fun e => by subst e; omega) (fun e => by subst e; omega)
  obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc', -⟩ :=
    exists_three_nbrs (hcub (by rw [SimpleGraph.dist_self]; omega))
  obtain ⟨f, hT, -, -, -⟩ := exists_isTree hc hcub h1z ha2 hb2 hb3 ha hb hc' hab hac hbc
  obtain ⟨lh, hlh1, hlh2, hfh⟩ := hT.cover₃ hc dxh
  have hanc_rng : 1 ≤ anc lh ∧ anc lh ≤ 3 := by have := anc_of_three lh hlh2 hlh1; omega
  let b1 : ℕ := if anc lh = 1 then 2 else 1
  let b2 : ℕ := if anc lh = 3 then 2 else 3
  have hb1 : 0 < b1 ∧ b1 < 4 ∧ anc lh ≠ b1 := by dsimp [b1]; split_ifs <;> omega
  have hb2' : 0 < b2 ∧ b2 < 4 ∧ anc lh ≠ b2 := by dsimp [b2]; split_ifs <;> omega
  have hbb : b1 ≠ b2 := by dsimp [b1, b2]; split_ifs <;> omega
  have mk_d3 : ∀ br, 0 < br → br < 4 → anc lh ≠ br → G.dist (f br) (f lh) = 3 := by
    intro br h1 h2 hne
    have dbr : G.dist x (f br) = 1 := by rw [hT.dist br (by omega)]; interval_cases br <;> decide
    have wbh : 3 ≤ G.dist h (f br) := hfh ▸ H.dist_ge_three_of_anc_ne hT h1z h1 h2 hlh1 hlh2 hne
    have wbk : 3 ≤ G.dist k (f br) := by
      have t := dist_le_dist_add hc x (f br) k; rw [dbr] at t; rw [SimpleGraph.dist_comm (u := k)]; omega
    rw [hfh]
    exact H.dist_h_eq_three_of_no_t0_no_t2 no_t0 no_t2 ⟨wbh, wbk⟩
  exact H.no_both_see_l3_tree hT h1z ha2 hb1.1 hb1.2.1 hb2'.1 hb2'.2.1 hbb hlh1 hlh2 hb1.2.2 hb2'.2.2
    (mk_d3 b1 hb1.1 hb1.2.1 hb1.2.2) (mk_d3 b2 hb2'.1 hb2'.2.1 hb2'.2.2)

/-- At `b₃ = 1, t = 1` with `horiz₃ = 0`, some branch not containing `h` has `f b ∈ W` yet cannot
reach `h` at distance `3`, contradicting `dist_h_eq_three_of_no_t0_no_t2`. -/
theorem no_b3_t1_no_hor
    (no_t0 : ∀ w : V, H.IsW w → 1 ≤ ∑ u ∈ layer G w 3, (G.degree u - 3))
    (no_a2 : ∀ w : V, H.IsW w → horiz G w 2 = 0)
    (no_t2 : ∀ w : V, H.IsW w → ∑ u ∈ layer G w 3, (G.degree u - 3) ≠ 2)
    {x : V} (hx : H.IsW x)
    (hb3 : surplus G x 3 = 1) (ht1 : ∑ u ∈ layer G x 3, (G.degree u - 3) = 1)
    (h3z : horiz G x 3 = 0) : False := by
  have hc := H.conn
  have ha2 := no_a2 x hx
  have h1z := H.horiz_one_eq_zero hx.1 hx.2
  have hb2 := H.surplus_two_eq_zero hx.1 hx.2
  rw [H.excess_eq x] at ht1
  have dxh : G.dist x h = 3 := by by_contra h'; by_cases hk : G.dist x k = 3 <;> simp [h', hk] at ht1
  have dxk : G.dist x k = 4 := by
    have le4 := H.diam.2 x k; have ne3 : G.dist x k ≠ 3 := by intro h'; simp [dxh, h'] at ht1
    have := hx.2; rw [SimpleGraph.dist_comm] at this; omega
  have hcub : ∀ {v}, G.dist x v ≤ 2 → G.degree v = 3 := fun {v} dv =>
    H.cubic v (fun e => by subst e; omega) (fun e => by subst e; omega)
  obtain ⟨f, hM⟩ := MergedTree.exists_mtree hc hcub h1z ha2 hb2 H.no4 hb3
  obtain ⟨lh, hlh1, hlh2, hfh⟩ := hM.cover₃ hc dxh
  let b : ℕ := if lh < 17 then 3 else 1
  have hb_lt : b < 4 := by dsimp [b]; split_ifs <;> omega
  have hb_pos : 0 < b := by dsimp [b]; split_ifs <;> omega
  have hzero : (mLabelMask lh >>> (b - 1)) % 2 = 0 := by
    have : ∀ u ∈ mparents, (mLabelMask u >>> ((if u < 17 then 3 else 1) - 1)) % 2 = 0 := by decide
    exact this lh (mem_mparents_iff.mpr ⟨hlh1, hlh2⟩)
  have db : G.dist x (f b) = 1 := by rw [hM.dist b (by omega)]; exact lay_one b (by omega) hb_pos hb_lt
  have wbk : 3 ≤ G.dist k (f b) := by
    have t := dist_le_dist_add hc x (f b) k; rw [db] at t; rw [SimpleGraph.dist_comm (u := k)]; omega
  have wbh : 3 ≤ G.dist h (f b) := hfh ▸ mtree_dist_ge_three_of_mask_zero hc hM h1z hb_pos hb_lt hlh1 hlh2 hzero
  have hd3 := H.dist_h_eq_three_of_no_t0_no_t2 no_t0 no_t2 ⟨wbh, wbk⟩
  obtain ⟨p, q, _, hpq, hqh, dp, dq⟩ := dist_three_step_layer3 hc h1z db dxh hd3
  rcases dq with dq2 | dq3
  · exact not_adj_of_horiz_eq_zero ha2 dp dq2 hpq
  · exact not_adj_of_horiz_eq_zero h3z dq3 dxh hqh

theorem no_t3_same_branch
    (no_t0 : ∀ w : V, H.IsW w → 1 ≤ ∑ u ∈ layer G w 3, (G.degree u - 3))
    (no_t2 : ∀ w : V, H.IsW w → ∑ u ∈ layer G w 3, (G.degree u - 3) ≠ 2)
    {x : V} {f : ℕ → V} (hT : IsTree G x f)
    (h1z : horiz G x 1 = 0) (ha2 : horiz G x 2 = 0)
    {lh lk : ℕ} (hlh1 : 10 ≤ lh) (hlh2 : lh < 22) (hlk1 : 10 ≤ lk) (hlk2 : lk < 22)
    (hfh : f lh = h) (hfk : f lk = k) (hsame : anc lh = anc lk) : False := by
  have hanc_rng : 1 ≤ anc lh ∧ anc lh ≤ 3 := by have := anc_of_three lh hlh2 hlh1; omega
  let b1 : ℕ := if anc lh = 1 then 2 else 1
  let b2 : ℕ := if anc lh = 3 then 2 else 3
  have hb1 : 0 < b1 ∧ b1 < 4 ∧ anc lh ≠ b1 := by dsimp [b1]; split_ifs <;> omega
  have hb2' : 0 < b2 ∧ b2 < 4 ∧ anc lh ≠ b2 := by dsimp [b2]; split_ifs <;> omega
  have hbb : b1 ≠ b2 := by dsimp [b1, b2]; split_ifs <;> omega
  have mk_d3 : ∀ br, 0 < br → br < 4 → anc lh ≠ br → G.dist (f br) (f lh) = 3 := by
    intro br h1 h2 hne
    have wbh : 3 ≤ G.dist h (f br) := hfh ▸ H.dist_ge_three_of_anc_ne hT h1z h1 h2 hlh1 hlh2 hne
    have wbk : 3 ≤ G.dist k (f br) := hfk ▸ H.dist_ge_three_of_anc_ne hT h1z h1 h2 hlk1 hlk2 (hsame ▸ hne)
    rw [hfh]
    exact H.dist_h_eq_three_of_no_t0_no_t2 no_t0 no_t2 ⟨wbh, wbk⟩
  exact H.no_both_see_l3_tree hT h1z ha2 hb1.1 hb1.2.1 hb2'.1 hb2'.2.1 hbb hlh1 hlh2 hb1.2.2 hb2'.2.2
    (mk_d3 b1 hb1.1 hb1.2.1 hb1.2.2) (mk_d3 b2 hb2'.1 hb2'.2.1 hb2'.2.2)

end Hyp

end MathProofs.ErdosGyarfas.DiameterFour.MixedHub41
