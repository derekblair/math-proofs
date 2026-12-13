import MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour42.Basic
import MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour42.CaseT0
import MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour42.CaseNot0Mixed
import MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFourAdj.Certs42

/-!
# Two degree-four hubs at order 42: `t > 0`, rooted-tree case (`b₃ = 0`)

When every W-root sees at least one hub at distance three (`ht`), at a W-root `x` with two
W-neighbours `y ≠ z`, we already know `horiz G x 2 = 0` (`Hyp.horiz_two_eq_zero`) and
`surplus G x 3 = 0` (`Hyp.surplus_three_eq_zero`), so `x` roots a 22-vertex tree `IsTree G x f₀`
with `f₀ 1 = y`, `f₀ 2 = z`.

* **Subcase `t = 1`** (`G.dist x h = 3, G.dist x k = 4`, up to swapping `h ↔ k`):
  neither `y` and `z` can both see `h` (`C₈` through `x`) nor both see `k` (`C₈` through `x`
  since `b₃ = 0`), so after swapping `1 ↔ 2` if needed, `y` sees `k` (placing `k` in branch `1`)
  and `z` sees `h` via a B-to-C horizontal edge, normalizing to `h = 18` and `(14, 18)`. The
  deficit equation `h₃ + b₄ = 5` gives `(4, 1)` (`lookupT1_2h1f`) or `(2, 3)` (`lookupT1_1h3f`),
  both dispatched to `CertsT1.refuted`.
* **Subcase `t = 2`** (`G.dist x h = 3, G.dist x k = 3`):
  both hubs lie in branch `C` (`18..21`), `y` sees one and `z` sees the other (else `C₈`),
  normalizing to `h = 18`, `k = hb ∈ {19, 20}`, with horizontals `(10, 18), (14, hb)`. The deficit
  equation `h₃ + b₄ = 6` gives `(6, 0)` (`lookupT2_3h0f`) or `(4, 2)` (`lookupT2_2h2f`), both
  dispatched to `CertsT2.refuted`.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour42

open SimpleGraph Finset RootedTree TreeChart Normalize CertsT1 CertsT2

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def leafBitsOf (b off : ℕ) : ℕ :=
  let s := off / 2
  let l0 := off % 2
  (s <<< (3 * b)) ||| (l0 <<< (3 * b + 1 + s))

private def normT1Code (uB lh : ℕ) : ℕ :=
  leafBitsOf 1 (uB - 14) ||| leafBitsOf 2 (lh - 18)

private theorem normT1_ok : ∀ uB ∈ [14, 15, 16, 17], ∀ lh ∈ [18, 19, 20, 21],
    let c := normT1Code uB lh
    c < 512 ∧ fullAut c 14 = uB ∧ fullAut c 18 = lh := by decide +kernel

private def normT2Code (uA uB lh lk : ℕ) : ℕ × ℕ :=
  let bAB := leafBitsOf 0 (uA - 10) ||| leafBitsOf 1 (uB - 14)
  let c0 := bAB ||| leafBitsOf 2 (lh - 18)
  let s := (lh - 18) / 2
  let c1 := c0 ||| (1 <<< (7 + (1 - s)))
  if fullAut c0 19 == lk then (c0, 19)
  else if fullAut c0 20 == lk then (c0, 20)
  else (c1, 20)

private theorem normT2_ok : ∀ uA ∈ [10, 11, 12, 13], ∀ uB ∈ [14, 15, 16, 17],
    ∀ lh ∈ [18, 19, 20, 21], ∀ lk ∈ [18, 19, 20, 21], lh ≠ lk →
    let r := normT2Code uA uB lh lk
    r.1 < 512 ∧ r.2 ∈ [19, 20] ∧
    fullAut r.1 10 = uA ∧ fullAut r.1 14 = uB ∧
    fullAut r.1 18 = lh ∧ fullAut r.1 r.2 = lk := by decide +kernel

private theorem orbitsT1_spec : ∀ p ∈ orbitsT1,
    p.1.Nodup ∧ (∀ e ∈ p.1, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22) ∧
    p.2.Nodup ∧ (∀ e ∈ p.2, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 ∧ anc e.1 = anc e.2) ∧
    22 + p.2.length + (freshSlots [(18, 1)] p.1 p.2).length = 42 := by decide +kernel

private theorem orbitsT2_spec : ∀ p ∈ orbitsT2,
    (p.1 = 19 ∨ p.1 = 20) ∧
    p.2.1.Nodup ∧ (∀ e ∈ p.2.1, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22) ∧
    p.2.2.Nodup ∧ (∀ e ∈ p.2.2, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 ∧ anc e.1 = anc e.2) ∧
    22 + p.2.2.length + (freshSlots [(18, 1), (p.1, 1)] p.2.1 p.2.2).length = 42 := by
  decide +kernel

private theorem mem_validFolds' : ∀ a ∈ parents, ∀ b ∈ parents, a < b →
    anc a = anc b → par a ≠ par b → (a, b) ∈ validFolds := by decide

private theorem validFolds_spec : ∀ e ∈ validFolds,
    10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 ∧ anc e.1 = anc e.2 := by decide

private theorem validFolds_len : validFolds.length = 12 := by decide

/-- Feasibility `isFeas near hor (rlist.map Prod.snd) = true` directly from vertex degrees in a
rooted tree. -/
private theorem isFeas_of_tree {x : V} {f : ℕ → V} (hT : IsTree G x f)
    {near hor : List (ℕ × ℕ)} {rlist : List (V × ℕ × ℕ)}
    (hdeg : ∀ l, 10 ≤ l → l < 22 → G.degree (f l) = 3 + excessOf near l)
    (hhor_nd : hor.Nodup)
    (hhor_v : ∀ e ∈ hor, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 ∧ G.Adj (f e.1) (f e.2))
    (hr_nd : (rlist.map Prod.fst).Nodup)
    (hr_v : ∀ t ∈ rlist, G.dist x t.1 = 4 ∧ 10 ≤ t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 22 ∧
      G.Adj t.1 (f t.2.1) ∧ G.Adj t.1 (f t.2.2)) :
    isFeas near hor (rlist.map Prod.snd) = true := by
  have : DecidableEq V := Classical.decEq V
  unfold isFeas
  rw [List.all_eq_true]
  intro l hl
  obtain ⟨hl1, hl2⟩ := mem_parents_iff.mp hl
  rw [decide_eq_true_eq]
  let HorN : Finset V :=
    ((hor.filter fun e => decide (e.1 = l ∨ e.2 = l)).map
      fun e => if e.1 = l then f e.2 else f e.1).toFinset
  let FoldN : Finset V :=
    ((rlist.filter fun t => decide (t.2.1 = l ∨ t.2.2 = l)).map Prod.fst).toFinset
  have hHor_card : #HorN = pairDeg hor l := by
    unfold HorN pairDeg
    rw [List.toFinset_card_of_nodup]
    · exact List.length_map ..
    · refine (hhor_nd.filter _).map_on ?_
      intro e₁ he₁ e₂ he₂ heq
      rw [List.mem_filter] at he₁ he₂
      have v1 := hhor_v e₁ he₁.1
      have v2 := hhor_v e₂ he₂.1
      have h1 : e₁.1 = l ∨ e₁.2 = l := of_decide_eq_true he₁.2
      have h2 : e₂.1 = l ∨ e₂.2 = l := of_decide_eq_true he₂.2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · simp only [h1, h2, ↓reduceIte] at heq
        exact Prod.ext (h1.trans h2.symm) (hT.inj _ v1.2.2.1 _ v2.2.2.1 heq)
      · have hn2 : e₂.1 ≠ l := by omega
        simp only [h1, hn2, ↓reduceIte] at heq
        have := hT.inj _ v1.2.2.1 _ (by omega) heq; omega
      · have hn1 : e₁.1 ≠ l := by omega
        simp only [hn1, h2, ↓reduceIte] at heq
        have := hT.inj _ (by omega) _ v2.2.2.1 heq; omega
      · have hn1 : e₁.1 ≠ l := by omega
        have hn2 : e₂.1 ≠ l := by omega
        simp only [hn1, hn2, ↓reduceIte] at heq
        exact Prod.ext (hT.inj _ (by omega) _ (by omega) heq) (h1.trans h2.symm)
  have hFold_card : #FoldN = pairDeg (rlist.map Prod.snd) l := by
    unfold FoldN pairDeg
    have hnd : ((rlist.filter fun t => decide (t.2.1 = l ∨ t.2.2 = l)).map Prod.fst).Nodup :=
      hr_nd.sublist (List.filter_sublist.map Prod.fst)
    rw [List.toFinset_card_of_nodup hnd, List.length_map, List.filter_map]
    simp [Function.comp_def]
  have hHor_sub : ∀ w ∈ HorN, G.Adj (f l) w ∧ G.dist x w = 3 := by
    intro w hw
    simp only [HorN, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hw
    obtain ⟨e, ⟨he, h1 | h1⟩, rfl⟩ := hw
    · have hv := hhor_v e he
      simp only [h1, ↓reduceIte]
      exact ⟨h1 ▸ hv.2.2.2, (hT.dists_three (by omega) hv.2.2.1).1⟩
    · have hv := hhor_v e he
      have hn : e.1 ≠ l := by omega
      simp only [hn, ↓reduceIte]
      exact ⟨(h1 ▸ hv.2.2.2).symm, (hT.dists_three hv.1 (by omega)).1⟩
  have hFold_sub : ∀ w ∈ FoldN, G.Adj (f l) w ∧ G.dist x w = 4 := by
    intro w hw
    simp only [FoldN, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hw
    obtain ⟨t, ⟨ht, h1 | h1⟩, rfl⟩ := hw
    · have hv := hr_v t ht; exact ⟨h1 ▸ hv.2.2.2.2.1.symm, hv.1⟩
    · have hv := hr_v t ht; exact ⟨h1 ▸ hv.2.2.2.2.2.symm, hv.1⟩
  have hdp : G.dist x (f (par l)) = 2 := (hT.dists_three hl1 hl2).2.1
  have hsub : ({f (par l)} ∪ HorN) ∪ FoldN ⊆ G.neighborFinset (f l) := by
    intro w hw
    simp only [mem_union, mem_singleton, mem_neighborFinset] at hw ⊢
    rcases hw with (rfl | hw) | hw
    · exact (hT.adj l (by omega) hl2).symm
    · exact (hHor_sub w hw).1
    · exact (hFold_sub w hw).1
  have hd1 : Disjoint ({f (par l)} : Finset V) HorN := by
    rw [disjoint_singleton_left]; intro hm; have := (hHor_sub _ hm).2; omega
  have hd2 : Disjoint ({f (par l)} ∪ HorN) FoldN := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    have h4 := (hFold_sub w hw2).2
    rcases mem_union.mp hw1 with hw1 | hw1
    · rw [mem_singleton.mp hw1] at h4; omega
    · have := (hHor_sub w hw1).2; omega
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, card_singleton, hHor_card, hFold_card,
    card_neighborFinset_eq_degree, hdeg l hl1 hl2] at hcard
  omega

/-- Extract the fold parent pair in `validFolds` of a fold vertex `r` in a rooted tree. -/
private theorem extract_fold_pair {x : V} {f : ℕ → V} (hc : G.Connected) (hT : IsTree G x f)
    (no4 : ¬HasCycleOfLength G 4) (no8 : ¬HasCycleOfLength G 8) {r : V}
    (dr : G.dist x r = 4) (nr : 2 ≤ nbrAt G x r 3) :
    ∃ e ∈ validFolds, G.Adj r (f e.1) ∧ G.Adj r (f e.2) := by
  obtain ⟨p₁, p₂, hp12, dp₁, dp₂, a₁, a₂⟩ := exists_two_nbrAt nr
  obtain ⟨u₀, hu₀, hu₀', rfl⟩ := hT.cover₃ hc dp₁
  obtain ⟨v₀, hv₀, hv₀', rfl⟩ := hT.cover₃ hc dp₂
  have huv : u₀ ≠ v₀ := fun e => hp12 (congrArg f e)
  obtain ⟨hanc, hpar⟩ := fold_parents_of_tree hT no4 no8 dr hu₀ hu₀' hv₀ hv₀' huv a₁ a₂
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · exact ⟨(u₀, v₀), mem_validFolds' u₀ (mem_parents_iff.mpr ⟨hu₀, hu₀'⟩)
      v₀ (mem_parents_iff.mpr ⟨hv₀, hv₀'⟩) hlt hanc hpar, a₁, a₂⟩
  · exact ⟨(v₀, u₀), mem_validFolds' v₀ (mem_parents_iff.mpr ⟨hv₀, hv₀'⟩)
      u₀ (mem_parents_iff.mpr ⟨hu₀, hu₀'⟩) hgt hanc.symm hpar.symm, a₂, a₁⟩

/-- Given `r` with fold pair `e ∈ validFolds`, produce its index `< 12` in `validFolds`. -/
private theorem fold_idx_spec {e : ℕ × ℕ} (he : e ∈ validFolds) :
    validFolds.idxOf e < 12 ∧ validFolds.getD (validFolds.idxOf e) (10, 12) = e := by
  have hlt : validFolds.idxOf e < validFolds.length := List.idxOf_lt_length_of_mem he
  rw [validFolds_len] at hlt
  refine ⟨hlt, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_idxOf he]
  rfl

/-- In a rooted tree with `horiz₁ = horiz₂ = 0`, `f 1` and `f 2` cannot both see the same
branch-3 vertex `f lu` (`18 ≤ lu < 22`) at distance three (gives `C₈`). -/
private theorem no_both_see_branch3 {x : V} {f : ℕ → V} (hc : G.Connected) (hT : IsTree G x f)
    (h1 : horiz G x 1 = 0) (h2 : horiz G x 2 = 0) (no8 : ¬HasCycleOfLength G 8)
    {lu : ℕ} (hlu : 18 ≤ lu) (hlu' : lu < 22)
    (d1 : G.dist (f 1) (f lu) = 3) (d2 : G.dist (f 2) (f lu) = 3) : False := by
  obtain ⟨uA, huA, huA', haA, hAu⟩ :=
    exists_horiz_of_dist_three hc hT h1 h2 (by omega) (by omega) (by omega) hlu' d1
  obtain ⟨uB, huB, huB', haB, hBu⟩ :=
    exists_horiz_of_dist_three hc hT h1 h2 (by omega) (by omega) (by omega) hlu' d2
  obtain ⟨hduA, hdpA, hdaA⟩ := hT.dists_three huA huA'
  obtain ⟨hduB, hdpB, hdaB⟩ := hT.dists_three huB huB'
  obtain ⟨hdu, -, -⟩ := hT.dists_three (by omega : 10 ≤ lu) hlu'
  obtain ⟨xaA, apA, auA⟩ := hT.path_three huA huA'
  obtain ⟨xaB, apB, auB⟩ := hT.path_three huB huB'
  have dx : G.dist x x = 0 := SimpleGraph.dist_self
  have ha_lu : anc lu = 3 := by unfold anc; split_ifs <;> omega
  have h12 : f (anc uA) ≠ f (anc uB) := fun e => by
    have := hT.inj _ (by omega) _ (by omega) e; omega
  have hp12 : f (par uA) ≠ f (par uB) := fun e => by
    have hpA := (anc_of_three uA huA' huA).2.2.2.2.1
    have hpB := (anc_of_three uB huB' huB).2.2.2.2.1
    have heq := hT.inj _ (by omega) _ (by omega) e
    have hpa := par_par_eq_anc uA huA' huA
    have hpb := par_par_eq_anc uB huB' huB
    rw [heq] at hpa; omega
  have nuAB : f uA ≠ f uB := fun e => by
    have := hT.inj uA huA' uB huB' e; rw [this] at haA; omega
  have nuAu : f uA ≠ f lu := fun e => by
    have := hT.inj uA huA' lu hlu' e; rw [this] at haA; omega
  have nuBu : f uB ≠ f lu := fun e => by
    have := hT.inj uB huB' lu hlu' e; rw [this] at haB; omega
  exact no8 (hasCycleOfLength_eight xaA apA auA hAu hBu.symm auB.symm apB.symm xaB.symm
    (by nodup_by neq_at (G.dist x)))

/-- In a rooted tree (`b₃ = 0`), `f 1` and `f 2` cannot both see the same rim vertex `w` at
distance three (gives `C₈`). -/
private theorem no_both_see_rim {x : V} {f : ℕ → V} (hc : G.Connected) (hT : IsTree G x f)
    (b2 : surplus G x 2 = 0) (b3 : surplus G x 3 = 0) (no8 : ¬HasCycleOfLength G 8)
    {w : V} (dw : G.dist x w = 4)
    (d1 : G.dist (f 1) w = 3) (d2 : G.dist (f 2) w = 3) : False := by
  have df1 : G.dist x (f 1) = 1 := by rw [hT.dist 1 (by decide)]; decide
  have df2 : G.dist x (f 2) = 1 := by rw [hT.dist 2 (by decide)]; decide
  have ax1 : G.Adj x (f 1) := by
    have h := hT.adj 1 (by decide) (by decide); change G.Adj (f 0) (f 1) at h; rwa [hT.root] at h
  have ax2 : G.Adj x (f 2) := by
    have h := hT.adj 2 (by decide) (by decide); change G.Adj (f 0) (f 2) at h; rwa [hT.root] at h
  obtain ⟨p₁, q₁, hp₁, hq₁, hw₁, dp₁, dq₁⟩ := dist_three_step_layer4 hc df1 dw d1
  obtain ⟨p₂, q₂, hp₂, hq₂, hw₂, dp₂, dq₂⟩ := dist_three_step_layer4 hc df2 dw d2
  have h12 : f 1 ≠ f 2 := fun e => by have := hT.inj 1 (by decide) 2 (by decide) e; omega
  have hp12 : p₁ ≠ p₂ := ne_of_parent_ne rfl b2 dp₁ df1 df2 hp₁ hp₂ h12
  have hq12 : q₁ ≠ q₂ := ne_of_parent_ne rfl b3 dq₁ dp₁ dp₂ hq₁ hq₂ hp12
  have dx : G.dist x x = 0 := SimpleGraph.dist_self
  exact no8 (hasCycleOfLength_eight ax1 hp₁ hq₁ hw₁ hw₂.symm hq₂.symm hp₂.symm ax2.symm
    (by nodup_by neq_at (G.dist x)))

omit [Fintype V] [DecidableRel G.Adj] in
/-- In a rooted tree, any layer-three vertex at distance `≥ 3` from `f 1` and `f 2` lies in
branch `3` (`18..21`). -/
private theorem mem_branch3_of_far {x : V} {f : ℕ → V} (hc : G.Connected) (hT : IsTree G x f)
    {u : V} (du : G.dist x u = 3) (d1 : 3 ≤ G.dist u (f 1)) (d2 : 3 ≤ G.dist u (f 2)) :
    ∃ lu ∈ [18, 19, 20, 21], f lu = u := by
  obtain ⟨lu, hlu, hlu', rfl⟩ := hT.cover₃ hc du
  have ha1 : anc lu ≠ 1 := by
    intro h; have := hT.dist_anc hc hlu hlu'; rw [h, SimpleGraph.dist_comm] at this; omega
  have ha2 : anc lu ≠ 2 := by
    intro h; have := hT.dist_anc hc hlu hlu'; rw [h, SimpleGraph.dist_comm] at this; omega
  have ha3 : anc lu = 3 := by
    have := (anc_of_three lu hlu' hlu).1; have := (anc_of_three lu hlu' hlu).2.1; omega
  have h18 : 18 ≤ lu := by unfold anc at ha3; split_ifs at ha3 <;> omega
  exact ⟨lu, by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, rfl⟩

/-- Extract a layer-three parent in branch `1` (`10..13`) of a rim vertex `w` seen by `f 1` at
distance three. -/
private theorem exists_branch1_parent {x : V} {f : ℕ → V} (hc : G.Connected) (hT : IsTree G x f)
    {w : V} (dw : G.dist x w = 4) (d1 : G.dist (f 1) w = 3) :
    ∃ u, 10 ≤ u ∧ u < 22 ∧ anc u = 1 ∧ G.Adj (f u) w := by
  have df1 : G.dist x (f 1) = 1 := by rw [hT.dist 1 (by decide)]; decide
  obtain ⟨p, q, h1p, hpq, hqw, dp, dq⟩ := dist_three_step_layer4 hc df1 dw d1
  obtain ⟨u, hu, hu', rfl⟩ := hT.cover₃ hc dq
  have hpu : p = f (par u) := hT.up u hu hu' p hpq.symm dp
  have hp_lt : par u < 10 := par_lt_ten u hu'
  have hp4 : 4 ≤ par u := (anc_of_three u hu' hu).2.2.2.1
  have h1p' : G.Adj (f (par u)) (f 1) := by rw [← hpu]; exact h1p.symm
  obtain ⟨j, hj, hmj, heq1⟩ := hT.nbr (par u) hp_lt (f 1) h1p'
  have hj1 : j = 1 := hT.inj j hj 1 (by decide) heq1.symm
  rw [hj1] at hmj
  have hpar2 : 1 = par (par u) := by
    rcases hmj with ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · have := lay_par 1 (by decide) (by decide); rw [h] at this
      have := lay_two_three (par u) (by omega) hp4
      have : chartLayer 1 = 1 := by decide
      omega
  rw [par_par_eq_anc u hu' hu] at hpar2
  exact ⟨u, hu, hu', hpar2.symm, hqw⟩

variable {h k : V}

namespace Hyp

variable (H : Hyp G h k)
include H

/-- **Case `t > 0`, rooted tree (`b₃ = 0`):** no W-root with two W-neighbours can exist when
every W-root sees at least one hub at distance three. -/
theorem false_of_not0_tree (ht : ∀ w, 3 ≤ G.dist h w → 3 ≤ G.dist k w →
    G.dist w h = 3 ∨ G.dist w k = 3) {x y z : V} (hyz : y ≠ z) (hxy : G.Adj x y) (hxz : G.Adj x z)
    (hxh : 3 ≤ G.dist h x) (hxk : 3 ≤ G.dist k x) (hyh : 3 ≤ G.dist h y) (hyk : 3 ≤ G.dist k y)
    (hzh : 3 ≤ G.dist h z) (hzk : 3 ≤ G.dist k z) : False := by
  have : DecidableEq V := Classical.decEq V
  have hc := H.conn
  have h2 := H.horiz_two_eq_zero ht hyz hxy hxz hxh hxk hyh hyk hzh hzk
  have b3 := H.surplus_three_eq_zero ht hyz hxy hxz hxh hxk hyh hyk hzh hzk
  have hid := H.identity hxh hxk
  have hex := H.excess_le x
  have h1 : horiz G x 1 = 0 := by omega
  have b2 : surplus G x 2 = 0 := by omega
  have cub2 : ∀ {v}, G.dist x v ≤ 2 → G.degree v = 3 := fun hv =>
    H.cubic _ (by rintro rfl; rw [SimpleGraph.dist_comm] at hv; omega)
      (by rintro rfl; rw [SimpleGraph.dist_comm] at hv; omega)
  -- Pick the third neighbour `c` of `x` and build `IsTree G x f₀` with `f₀ 1 = y`, `f₀ 2 = z`.
  obtain ⟨c, hxc, hcy, hcz⟩ : ∃ c, G.Adj x c ∧ c ≠ y ∧ c ≠ z := by
    have hdegx : #(G.neighborFinset x) = 3 := by
      rw [card_neighborFinset_eq_degree, cub2 (by rw [SimpleGraph.dist_self]; omega)]
    have hsub : ({y, z} : Finset V) ⊂ G.neighborFinset x := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun w hw => ?_, fun heq => by have := congrArg Finset.card heq; rw [card_pair hyz, hdegx] at this; omega⟩
      simp only [mem_insert, mem_singleton, mem_neighborFinset] at hw ⊢
      rcases hw with rfl | rfl; exact hxy; exact hxz
    obtain ⟨c, hcN, hcnyz⟩ := Finset.exists_of_ssubset hsub
    simp only [mem_insert, mem_singleton, not_or] at hcnyz
    exact ⟨c, (mem_neighborFinset ..).mp hcN, hcnyz.1, hcnyz.2⟩
  obtain ⟨f₀, hT₀, hf1, hf2, -⟩ :=
    exists_isTree hc cub2 h1 h2 b2 b3 hxy hxz hxc hyz hcy.symm hcz.symm
  -- Split on `t(x) = 2` vs `t(x) = 1`.
  by_cases ht2 : 2 ≤ ∑ u ∈ layer G x 3, (G.degree u - 3)
  · -- **Subcase `t = 2`: `G.dist x h = 3` and `G.dist x k = 3` (`h₃ + b₄ = 6`).**
    obtain ⟨hxh3, hxk3⟩ := H.both_of_excess (w := x) ht2
    have hsum6 : horiz G x 3 + surplus G x 4 = 6 := by omega
    obtain ⟨lh₀, hlh₀, hflh₀⟩ := mem_branch3_of_far hc hT₀ hxh3 (by rw [hf1]; exact hyh) (by rw [hf2]; exact hzh)
    obtain ⟨lk₀, hlk₀, hflk₀⟩ := mem_branch3_of_far hc hT₀ hxk3 (by rw [hf1]; exact hyk) (by rw [hf2]; exact hzk)
    have hlh_b : 18 ≤ lh₀ ∧ lh₀ < 22 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlh₀; omega
    have hlk_b : 18 ≤ lk₀ ∧ lk₀ < 22 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlk₀; omega
    have hty := ht y hyh hyk
    have htz := ht z hzh hzk
    -- Helper running `t = 2` once `y` sees `h'` and `z` sees `k'`.
    have run_t2 : ∀ {h' k' : V} (H' : Hyp G h' k'),
        G.dist x h' = 3 → G.dist x k' = 3 →
        (∃ lh ∈ [18, 19, 20, 21], f₀ lh = h') → (∃ lk ∈ [18, 19, 20, 21], f₀ lk = k') →
        G.dist (f₀ 1) h' = 3 → G.dist (f₀ 2) k' = 3 → False := by
      intro h' k' H' dh' dk' ⟨lh, hlh, hflh⟩ ⟨lk, hlk, hflk⟩ d1h d2k
      have hlh_r : 18 ≤ lh ∧ lh < 22 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hlh; omega
      have hlk_r : 18 ≤ lk ∧ lk < 22 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hlk; omega
      have hne_lk : lh ≠ lk := fun e => H'.ne (hflh.symm.trans ((congrArg f₀ e).trans hflk))
      obtain ⟨uA, huA, huA', haA, hAh⟩ :=
        exists_horiz_of_dist_three hc hT₀ h1 h2 (by omega) (by omega) (by omega) hlh_r.2 (hflh ▸ d1h)
      obtain ⟨uB, huB, huB', haB, hBk⟩ :=
        exists_horiz_of_dist_three hc hT₀ h1 h2 (by omega) (by omega) (by omega) hlk_r.2 (hflk ▸ d2k)
      have huA_mem : uA ∈ [10, 11, 12, 13] := by
        have : uA < 14 := by unfold anc at haA; split_ifs at haA <;> omega
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      have huB_mem : uB ∈ [14, 15, 16, 17] := by
        have : 14 ≤ uB ∧ uB < 18 := by unfold anc at haB; split_ifs at haB <;> omega
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      -- Normalize `(uA, uB, lh, lk)` to `(10, 14, 18, hb)` with `hb ∈ [19, 20]`.
      have hn2 := normT2_ok uA huA_mem uB huB_mem lh hlh lk hlk hne_lk
      rcases hres0 : normT2Code uA uB lh lk with ⟨c₀, hb⟩
      rw [hres0] at hn2
      obtain ⟨-, hhb_mem, hc10, hc14, hc18, hchb⟩ := hn2
      have hhb_or : hb = 19 ∨ hb = 20 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hhb_mem; exact hhb_mem
      let f₁ := f₀ ∘ fullAut c₀
      have hT₁ : IsTree G x f₁ := hT₀.comp (isAut_fullAut c₀)
      have hf1_18 : f₁ 18 = h' := by change f₀ (fullAut c₀ 18) = h'; rw [hc18, hflh]
      have hf1_hb : f₁ hb = k' := by change f₀ (fullAut c₀ hb) = k'; rw [hchb, hflk]
      have ha10_18 : G.Adj (f₁ 10) (f₁ 18) := by
        change G.Adj (f₀ (fullAut c₀ 10)) (f₀ (fullAut c₀ 18)); rw [hc10, hc18]; exact hAh
      have ha14_hb : G.Adj (f₁ 14) (f₁ hb) := by
        change G.Adj (f₀ (fullAut c₀ 14)) (f₀ (fullAut c₀ hb)); rw [hc14, hchb]; exact hBk
      have hdeg₁ : ∀ l, 10 ≤ l → l < 22 → G.degree (f₁ l) = 3 + excessOf [(18, 1), (hb, 1)] l := by
        intro l hl hl'
        by_cases h18l : l = 18
        · subst h18l; rw [hf1_18, H'.dh]; rcases hhb_or with rfl | rfl <;> decide
        by_cases hbl : l = hb
        · subst hbl; rw [hf1_hb, H'.dk]; rcases hhb_or with rfl | rfl <;> decide
        · rw [H'.cubic (f₁ l) (fun e => h18l (hT₁.inj l hl' 18 (by decide) (e.trans hf1_18.symm)))
            (fun e => hbl (hT₁.inj l hl' hb (by omega) (e.trans hf1_hb.symm)))]
          have hex0 : excessOf [(18, 1), (hb, 1)] l = 0 := by
            simp [excessOf, Ne.symm h18l, Ne.symm hbl]
          rw [hex0]
      -- Finish given a lookup result `(code, rep)` into `orbitsT2`.
      have finish_t2 : ∀ (code : ℕ) (hor₁ : List (ℕ × ℕ)) (rlist₁ : List (V × ℕ × ℕ))
          (rep : ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)),
          rep.1 = hb →
          ((fullAut code 18 = 18 ∧ fullAut code hb = hb) ∨
           (fullAut code 18 = hb ∧ fullAut code hb = 18)) →
          rep ∈ orbitsT2 →
          mapsEdgeSet (fullAut code) rep.2.1 hor₁ = true →
          mapsEdgeSet (fullAut code) rep.2.2 (rlist₁.map Prod.snd) = true →
          (∀ d ∈ hor₁, G.Adj (f₁ d.1) (f₁ d.2)) →
          (∀ a b, 10 ≤ a → a < b → b < 22 → G.Adj (f₁ a) (f₁ b) → (a, b) ∈ hor₁) →
          (rlist₁.map Prod.fst).Nodup →
          (∀ t ∈ rlist₁, G.dist x t.1 = 4 ∧ 10 ≤ t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 22 ∧
            G.Adj t.1 (f₁ t.2.1) ∧ G.Adj t.1 (f₁ t.2.2)) →
          (∀ r, G.dist x r = 4 → 2 ≤ nbrAt G x r 3 → r ∈ rlist₁.map Prod.fst) → False := by
        intro code hor₁ rlist₁ rep hrep1 hswap hrep_mem hmap_h hmap_f hh1_adj hh1_all
          hr1_nd hr1_v hr1_all
        obtain ⟨-, hh_nd, hh_v, hf_nd, hf_v, hlen42⟩ := orbitsT2_spec rep hrep_mem
        let f := f₁ ∘ fullAut code
        have hT : IsTree G x f := hT₁.comp (isAut_fullAut code)
        obtain ⟨hh_adj, hh_all⟩ := horiz_transfer hT₁ (isAut_fullAut code) hmap_h hh_v hh1_adj hh1_all
        obtain ⟨rlist₂, hrmap₂, hrnd₂, hrv₂, hrall₂⟩ :=
          fold_transfer hT₁ (isAut_fullAut code) hf_v hr1_nd hr1_v hr1_all hmap_f hf_nd H'.no4
        have hflen : rlist₂.length = rep.2.2.length := by
          have := congrArg List.length hrmap₂; simpa using this
        have hdeg_f : ∀ l, 10 ≤ l → l < 22 → G.degree (f l) = 3 + excessOf [(18, 1), (hb, 1)] l := by
          intro l hl hl'
          have h18_eq : f 18 = h' ∧ f hb = k' ∨ f 18 = k' ∧ f hb = h' := by
            rcases hswap with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · exact Or.inl ⟨by change f₁ (fullAut code 18) = h'; rw [e1, hf1_18],
                            by change f₁ (fullAut code hb) = k'; rw [e2, hf1_hb]⟩
            · exact Or.inr ⟨by change f₁ (fullAut code 18) = k'; rw [e1, hf1_hb],
                            by change f₁ (fullAut code hb) = h'; rw [e2, hf1_18]⟩
          by_cases h18l : l = 18
          · subst h18l; rcases h18_eq with ⟨e1, -⟩ | ⟨e1, -⟩
            · rw [e1, H'.dh]; rcases hhb_or with rfl | rfl <;> decide
            · rw [e1, H'.dk]; rcases hhb_or with rfl | rfl <;> decide
          by_cases hbl : l = hb
          · subst hbl; rcases h18_eq with ⟨-, e2⟩ | ⟨-, e2⟩
            · rw [e2, H'.dk]; rcases hhb_or with rfl | rfl <;> decide
            · rw [e2, H'.dh]; rcases hhb_or with rfl | rfl <;> decide
          · have hfl_ne : f l ≠ h' ∧ f l ≠ k' := by
              rcases h18_eq with ⟨e1, e2⟩ | ⟨e1, e2⟩
              · exact ⟨fun e => h18l (hT.inj l hl' 18 (by decide) (e.trans e1.symm)),
                       fun e => hbl (hT.inj l hl' hb (by omega) (e.trans e2.symm))⟩
              · exact ⟨fun e => hbl (hT.inj l hl' hb (by omega) (e.trans e2.symm)),
                       fun e => h18l (hT.inj l hl' 18 (by decide) (e.trans e1.symm))⟩
            rw [H'.cubic (f l) hfl_ne.1 hfl_ne.2]
            have hex0 : excessOf [(18, 1), (hb, 1)] l = 0 := by
              simp [excessOf, Ne.symm h18l, Ne.symm hbl]
            rw [hex0]
        obtain ⟨-, g, hgt, hErange, hE, hCl, hfar, -⟩ :=
          TreeChart.exists_labels hc hT (n := 42) (near := [(18, 1), (hb, 1)])
            (hor := rep.2.1) (rlist := rlist₂) hdeg_f hh_nd hh_v hh_adj hh_all
            hrnd₂ hrv₂ (fun r dr => nbrAt_le_two_of_tree hc hT H'.no4 H'.no8 dr) hrall₂
            (by rw [hflen, hrmap₂, ← hrep1]; exact hlen42)
        rw [hrmap₂] at hErange hE hCl
        have href : Completion.Refuted 42 [(18, 4), (hb, 4)]
            (Completion.init 42 (TreeChart.E [(18, 1), (hb, 1)] rep.2.1 rep.2.2) cl 0 0) := by
          have := CertsT2.refuted rep.1 rep.2.1 rep.2.2 hrep_mem
          rwa [hrep1] at this
        rcases hswap with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact H'.false_of_chart_labels_init0 g hErange hE hCl hfar (by decide) (by omega)
            ((hgt 18 (by decide)).trans (by change f₁ (fullAut code 18) = h'; rw [e1, hf1_18]))
            ((hgt hb (by omega)).trans (by change f₁ (fullAut code hb) = k'; rw [e2, hf1_hb])) href
        · exact H'.symm.false_of_chart_labels_init0 g hErange hE hCl hfar (by decide) (by omega)
            ((hgt 18 (by decide)).trans (by change f₁ (fullAut code 18) = k'; rw [e1, hf1_hb]))
            ((hgt hb (by omega)).trans (by change f₁ (fullAut code hb) = h'; rw [e2, hf1_18])) href
      -- Since `[(10, 18), (14, hb)]` are two distinct horizontal edges, `4 ≤ horiz G x 3`.
      have h2_ge : 4 ≤ horiz G x 3 := by
        have := two_mul_le_horiz_of_tree hc hT₁ (es := [(10, 18), (14, hb)]) (by simp)
          (by intro e he; simp at he; rcases he with rfl | rfl
              · exact ⟨by omega, by omega, by omega, ha10_18⟩
              · exact ⟨by omega, by omega, by omega, ha14_hb⟩)
        simpa using this
      obtain ⟨mh, hmh⟩ := even_horiz (G := G) x 3
      by_cases h6 : horiz G x 3 = 6
      · -- `(h₃, b₄) = (6, 0)`: extract the 3rd horizontal edge `(a, b)`.
        have b4 : surplus G x 4 = 0 := by omega
        obtain ⟨a, b, ha, hab, hb', hnm, ha_ab⟩ :=
          exists_new_horiz hc hT₁ (es := [(10, 18), (14, hb)]) (by simp)
            (by intro e he; simp at he; rcases he with rfl | rfl
                · exact ⟨by omega, by omega, by omega, ha10_18⟩
                · exact ⟨by omega, by omega, by omega, ha14_hb⟩) (by simp; omega)
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnm
        by_cases h18hb : (a, b) = (18, hb)
        · -- Adjacent-hub subcase `(a, b) = (18, hb)`: refuted directly by `TwoDegreeFourAdj.Certs42`.
          obtain ⟨ha18, hbhb⟩ := Prod.mk.inj h18hb
          rw [ha18, hbhb] at ha_ab
          have hh1_all := all_horiz_of_eq hc hT₁ (es := [(10, 18), (14, hb), (18, hb)])
            (by rcases hhb_or with rfl | rfl <;> decide)
            (by intro e he; simp at he; rcases he with rfl | rfl | rfl
                · exact ⟨by omega, by omega, by omega, ha10_18⟩
                · exact ⟨by omega, by omega, by omega, ha14_hb⟩
                · exact ⟨by omega, by omega, by omega, ha_ab⟩) (by simp; omega)
          have hlen42 : 22 + ([] : List (V × ℕ × ℕ)).length +
              (freshSlots [(18, 1), (hb, 1)] [(10, 18), (14, hb), (18, hb)]
                (([] : List (V × ℕ × ℕ)).map Prod.snd)).length = 42 := by
            rcases hhb_or with rfl | rfl <;> (simp; decide)
          obtain ⟨-, g, hgt, hErange, hE, hCl, hfar, -⟩ :=
            TreeChart.exists_labels hc hT₁ (n := 42) (near := [(18, 1), (hb, 1)])
              (hor := [(10, 18), (14, hb), (18, hb)]) (rlist := []) hdeg₁
              (by rcases hhb_or with rfl | rfl <;> decide)
              (by rcases hhb_or with rfl | rfl <;> decide)
              (by intro e he; simp at he; rcases he with rfl | rfl | rfl
                  · exact ha10_18
                  · exact ha14_hb
                  · exact ha_ab)
              hh1_all (by simp) (fun _ hm => by cases hm)
              (fun r dr => nbrAt_le_two_of_tree hc hT₁ H'.no4 H'.no8 dr)
              (fun r dr nr => by
                have := sub_one_le_surplus (G := G) (y := x) (i := 3) (j := 4) rfl dr; omega)
              hlen42
          rcases hhb_or with rfl | rfl
          · exact H'.false_of_chart_labels_init0 g hErange hE hCl hfar (by decide) (by decide)
              ((hgt 18 (by decide)).trans hf1_18) ((hgt 19 (by decide)).trans hf1_hb)
              TwoDegreeFourAdj.Certs42.ref_42_19
          · exact H'.false_of_chart_labels_init0 g hErange hE hCl hfar (by decide) (by decide)
              ((hgt 18 (by decide)).trans hf1_18) ((hgt 20 (by decide)).trans hf1_hb)
              TwoDegreeFourAdj.Certs42.ref_42_20
        have hne_18hb : (a, b) ≠ (18, hb) := h18hb
        have hfeas : isFeas [(18, 1), (hb, 1)] [(10, 18), (14, hb), (a, b)] [] = true :=
          isFeas_of_tree hT₁ (rlist := []) hdeg₁
            (by simp [Ne.symm hnm.1, Ne.symm hnm.2])
            (by intro e he; simp at he; rcases he with rfl | rfl | rfl
                · exact ⟨by omega, by omega, by omega, ha10_18⟩
                · exact ⟨by omega, by omega, by omega, ha14_hb⟩
                · exact ⟨ha, hab, hb', ha_ab⟩)
            (by simp) (fun _ hm => by cases hm)
        have hl := lookupT2_3h0f_ok hb hhb_mem a (mem_parents_iff.mpr ⟨ha, by omega⟩)
          b (mem_parents_iff.mpr ⟨by omega, hb'⟩) hab hnm.1 hnm.2 hne_18hb hfeas
        rcases hres : lookupT2_3h0f hb a b with ⟨code, rep⟩
        rw [hres] at hl
        obtain ⟨-, hrep1, hswap, hrep_mem, hmap_h, hrep_f0⟩ := hl
        have hh1_all := all_horiz_of_eq hc hT₁ (es := [(10, 18), (14, hb), (a, b)])
          (by simp [Ne.symm hnm.1, Ne.symm hnm.2])
          (by intro e he; simp at he; rcases he with rfl | rfl | rfl
              · exact ⟨by omega, by omega, by omega, ha10_18⟩
              · exact ⟨by omega, by omega, by omega, ha14_hb⟩
              · exact ⟨ha, hab, hb', ha_ab⟩) (by simp; omega)
        exact finish_t2 code [(10, 18), (14, hb), (a, b)] [] rep hrep1 hswap hrep_mem hmap_h
          (by rw [hrep_f0]; simp [mapsEdgeSet])
          (by intro d hd; simp at hd; rcases hd with rfl | rfl | rfl; exact ha10_18; exact ha14_hb; exact ha_ab)
          hh1_all (by simp) (fun _ hm => by cases hm)
          (fun r dr nr => by
            have := sub_one_le_surplus (G := G) (y := x) (i := 3) (j := 4) rfl dr; omega)
      · -- `(h₃, b₄) = (4, 2)`: extract the 2 distinct folds and sort their `validFolds` indices.
        have h4 : horiz G x 3 = 4 := by omega
        have b4 : surplus G x 4 = 2 := by omega
        obtain ⟨r₁, dr₁, n₁⟩ := exists_two_le_nbrAt (G := G) (x := x) (i := 3) (j := 4) rfl (by omega)
        have hle₁ := nbrAt_le_two_of_tree hc hT₁ H'.no4 H'.no8 dr₁
        obtain ⟨r₂, hr12, dr₂, n₂⟩ := exists_second (rfl : 4 = 3 + 1) dr₁ (by omega) (by omega)
        obtain ⟨e₁, he₁, a₁1, a₁2⟩ := extract_fold_pair hc hT₁ H'.no4 H'.no8 dr₁ n₁
        obtain ⟨e₂, he₂, a₂1, a₂2⟩ := extract_fold_pair hc hT₁ H'.no4 H'.no8 dr₂ n₂
        have he12 : e₁ ≠ e₂ := fun heq => by
          rw [← heq] at a₂1 a₂2
          have hv := validFolds_spec e₁ he₁
          exact fold_pair_ne hT₁ H'.no4 hr12.symm (by omega) hv.2.2.1 (by omega) a₁1 a₁2 a₂1 a₂2
        obtain ⟨i₁, hi₁⟩ := fold_idx_spec he₁
        obtain ⟨i₂, hi₂⟩ := fold_idx_spec he₂
        have hi12 : validFolds.idxOf e₁ ≠ validFolds.idxOf e₂ :=
          fun h => he12 (hi₁.symm.trans ((congrArg (fun k => validFolds.getD k (10, 12)) h).trans hi₂))
        have hr_all_2 : ∀ r, G.dist x r = 4 → 2 ≤ nbrAt G x r 3 → r = r₁ ∨ r = r₂ := by
          intro r dr nr
          by_contra hnm; rw [not_or] at hnm
          have hsub : ({r₁, r₂, r} : Finset V) ⊆ layer G x 4 := by
            intro w hw; simp only [mem_insert, mem_singleton, mem_layer] at hw ⊢
            rcases hw with rfl | rfl | rfl <;> assumption
          have hsum := sum_le_sum_of_subset (f := fun w => nbrAt G x w 3 - 1) hsub
          rw [sum_insert (by simp [hr12.symm, Ne.symm hnm.1]),
            sum_insert (by simp [Ne.symm hnm.2]), sum_singleton] at hsum
          unfold surplus at b4
          change ∑ v ∈ layer G x 4, (nbrAt G x v 3 - 1) = 2 at b4; omega
        have hh1_all := all_horiz_of_eq hc hT₁ (es := [(10, 18), (14, hb)]) (by simp)
          (by intro e he; simp at he; rcases he with rfl | rfl
              · exact ⟨by omega, by omega, by omega, ha10_18⟩
              · exact ⟨by omega, by omega, by omega, ha14_hb⟩) (by simp; omega)
        have run_2f : ∀ (ra rb : V) (ia ib : ℕ),
            ra ≠ rb → ia < 12 → ib < 12 → ia < ib →
            G.dist x ra = 4 → G.dist x rb = 4 →
            let ea := validFolds.getD ia (10, 12); let eb := validFolds.getD ib (10, 12)
            ea ∈ validFolds → eb ∈ validFolds →
            G.Adj ra (f₁ ea.1) → G.Adj ra (f₁ ea.2) →
            G.Adj rb (f₁ eb.1) → G.Adj rb (f₁ eb.2) →
            (∀ r, G.dist x r = 4 → 2 ≤ nbrAt G x r 3 → r ∈ ([ra, rb] : List V)) → False := by
          intro ra rb ia ib hrab hia hib hiab dra drb ea eb hea heb aa1 aa2 ab1 ab2 hrall'
          have hva := validFolds_spec ea hea; have hvb := validFolds_spec eb heb
          have hfeas : isFeas [(18, 1), (hb, 1)] [(10, 18), (14, hb)] [ea, eb] = true :=
            isFeas_of_tree hT₁ (rlist := [(ra, ea), (rb, eb)]) hdeg₁ (by simp)
              (by intro e he; simp at he; rcases he with rfl | rfl
                  · exact ⟨by omega, by omega, by omega, ha10_18⟩
                  · exact ⟨by omega, by omega, by omega, ha14_hb⟩)
              (by simp [hrab])
              (by intro t ht; simp at ht; rcases ht with rfl | rfl
                  · exact ⟨dra, hva.1, hva.2.1, hva.2.2.1, aa1, aa2⟩
                  · exact ⟨drb, hvb.1, hvb.2.1, hvb.2.2.1, ab1, ab2⟩)
          have hl := lookupT2_2h2f_ok hb hhb_mem ia (List.mem_range.mpr hia)
            ib (List.mem_range.mpr hib) hiab hfeas
          rcases hres : lookupT2_2h2f hb ia ib with ⟨code, rep⟩
          rw [hres] at hl
          obtain ⟨-, hrep1, hswap, hrep_mem, hmap_h, hmap_f⟩ := hl
          exact finish_t2 code [(10, 18), (14, hb)] [(ra, ea), (rb, eb)] rep hrep1 hswap hrep_mem
            hmap_h (by simpa [ea, eb] using hmap_f)
            (by intro d hd; simp at hd; rcases hd with rfl | rfl; exact ha10_18; exact ha14_hb)
            hh1_all (by simp [hrab])
            (by intro t ht; simp at ht; rcases ht with rfl | rfl
                · exact ⟨dra, hva.1, hva.2.1, hva.2.2.1, aa1, aa2⟩
                · exact ⟨drb, hvb.1, hvb.2.1, hvb.2.2.1, ab1, ab2⟩)
            (by simpa using hrall')
        rcases lt_or_gt_of_ne hi12 with hlt | hgt
        · exact run_2f r₁ r₂ _ _ hr12.symm i₁ i₂ hlt dr₁ dr₂ (by rwa [hi₁]) (by rwa [hi₂])
            (by rwa [hi₁]) (by rwa [hi₁]) (by rwa [hi₂]) (by rwa [hi₂])
            (fun r dr nr => by rcases hr_all_2 r dr nr with rfl | rfl <;> simp)
        · exact run_2f r₂ r₁ _ _ hr12 i₂ i₁ hgt dr₂ dr₁ (by rwa [hi₂]) (by rwa [hi₁])
            (by rwa [hi₂]) (by rwa [hi₂]) (by rwa [hi₁]) (by rwa [hi₁])
            (fun r dr nr => by rcases hr_all_2 r dr nr with rfl | rfl <;> simp)
    -- Neither `h` nor `k` can be seen by both `y` and `z`.
    rcases hty with hyh3 | hyk3
    · have hzk3 : G.dist z k = 3 := htz.resolve_left fun hzh3 =>
        no_both_see_branch3 hc hT₀ h1 h2 H.no8 hlh_b.1 hlh_b.2
          (by rw [hf1, hflh₀]; exact hyh3) (by rw [hf2, hflh₀]; exact hzh3)
      exact run_t2 H hxh3 hxk3 ⟨lh₀, hlh₀, hflh₀⟩ ⟨lk₀, hlk₀, hflk₀⟩
        (by rw [hf1]; exact hyh3) (by rw [hf2]; exact hzk3)
    · have hzh3 : G.dist z h = 3 := htz.resolve_right fun hzk3 =>
        no_both_see_branch3 hc hT₀ h1 h2 H.no8 hlk_b.1 hlk_b.2
          (by rw [hf1, hflk₀]; exact hyk3) (by rw [hf2, hflk₀]; exact hzk3)
      exact run_t2 H.symm hxk3 hxh3 ⟨lk₀, hlk₀, hflk₀⟩ ⟨lh₀, hlh₀, hflh₀⟩
        (by rw [hf1]; exact hyk3) (by rw [hf2]; exact hzh3)
  · -- **Subcase `t = 1`: one hub at distance 3, the other at distance 4 (`h₃ + b₄ = 5`).**
    have run_t1 : ∀ {h' k' : V} (H' : Hyp G h' k'),
        G.dist x h' = 3 → G.dist x k' = 4 →
        3 ≤ G.dist h' y → 3 ≤ G.dist h' z →
        (G.dist y h' = 3 ∨ G.dist y k' = 3) → (G.dist z h' = 3 ∨ G.dist z k' = 3) → False := by
      intro h' k' H' dh' dk' dyh' dzh' hty' htz'
      have hsum5 : horiz G x 3 + surplus G x 4 = 5 := by
        have := H'.one_le_excess dh'; omega
      obtain ⟨lh₀, hlh₀, hflh₀⟩ := mem_branch3_of_far hc hT₀ dh' (by rw [hf1]; exact dyh') (by rw [hf2]; exact dzh')
      have hlh_b : 18 ≤ lh₀ ∧ lh₀ < 22 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hlh₀; omega
      -- Swap branches `1 ↔ 2` if needed so `f₁ 1` sees `k'` and `f₁ 2` sees `h'`.
      have hsplit : ∃ f₁ : ℕ → V, IsTree G x f₁ ∧
          (∃ lh ∈ [18, 19, 20, 21], f₁ lh = h') ∧
          G.dist (f₁ 1) k' = 3 ∧ G.dist (f₁ 2) h' = 3 := by
        rcases hty' with hyh3 | hyk3
        · have hzk3 : G.dist z k' = 3 := htz'.resolve_left fun hzh3 =>
            no_both_see_branch3 hc hT₀ h1 h2 H'.no8 hlh_b.1 hlh_b.2
              (by rw [hf1, hflh₀]; exact hyh3) (by rw [hf2, hflh₀]; exact hzh3)
          refine ⟨f₀ ∘ swapAB, hT₀.comp isAut_swapAB, ⟨lh₀, hlh₀, ?_⟩, ?_, ?_⟩
          · change f₀ (swapAB lh₀) = h'
            have : swapAB lh₀ = lh₀ := by unfold swapAB; split_ifs <;> omega
            rw [this, hflh₀]
          · change G.dist (f₀ (swapAB 1)) k' = 3; rw [show swapAB 1 = 2 by decide, hf2]; exact hzk3
          · change G.dist (f₀ (swapAB 2)) h' = 3; rw [show swapAB 2 = 1 by decide, hf1]; exact hyh3
        · have hzh3 : G.dist z h' = 3 := htz'.resolve_right fun hzk3 =>
            no_both_see_rim hc hT₀ b2 b3 H'.no8 dk'
              (by rw [hf1]; exact hyk3) (by rw [hf2]; exact hzk3)
          exact ⟨f₀, hT₀, ⟨lh₀, hlh₀, hflh₀⟩, by rw [hf1]; exact hyk3, by rw [hf2]; exact hzh3⟩
      obtain ⟨f₁, hT₁, ⟨lh₁, hlh₁, hflh₁⟩, d1k, d2h⟩ := hsplit
      have hlh1_r : 18 ≤ lh₁ ∧ lh₁ < 22 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hlh₁; omega
      obtain ⟨uB, huB, huB', haB, hBh⟩ :=
        exists_horiz_of_dist_three hc hT₁ h1 h2 (by omega) (by omega) (by omega) hlh1_r.2 (hflh₁ ▸ d2h)
      have huB_mem : uB ∈ [14, 15, 16, 17] := by
        have : 14 ≤ uB ∧ uB < 18 := by unfold anc at haB; split_ifs at haB <;> omega
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      -- Normalize `(uB, lh₁)` to `(14, 18)` via `leafAut` (fixing branches 1, 2, 3!).
      have hn1 := normT1_ok uB huB_mem lh₁ hlh₁
      generalize normT1Code uB lh₁ = c₀ at hn1
      obtain ⟨hc₀_lt, hc14, hc18⟩ := hn1
      let f₂ := f₁ ∘ fullAut c₀
      have hT₂ : IsTree G x f₂ := hT₁.comp (isAut_fullAut c₀)
      have hf2_1 : f₂ 1 = f₁ 1 := by
        change f₁ (fullAut c₀ 1) = f₁ 1; rw [(fullAut_fix_all hc₀_lt).1]
      have hf2_18 : f₂ 18 = h' := by change f₁ (fullAut c₀ 18) = h'; rw [hc18, hflh₁]
      have ha14_18 : G.Adj (f₂ 14) (f₂ 18) := by
        change G.Adj (f₁ (fullAut c₀ 14)) (f₁ (fullAut c₀ 18)); rw [hc14, hc18]; exact hBh
      have hdeg₂ : ∀ l, 10 ≤ l → l < 22 → G.degree (f₂ l) = 3 + excessOf [(18, 1)] l := by
        intro l hl hl'
        by_cases h18l : l = 18
        · subst h18l; rw [hf2_18, H'.dh]; decide
        · rw [H'.cubic (f₂ l) (fun e => h18l (hT₂.inj l hl' 18 (by decide) (e.trans hf2_18.symm)))
            (fun e => by have := (hT₂.dists_three hl hl').1; rw [e] at this; omega)]
          have hex0 : excessOf [(18, 1)] l = 0 := by
            simp [excessOf, Ne.symm h18l]
          rw [hex0]
      -- Finish given a lookup result `(code, rep)` into `orbitsT1`.
      have finish_t1 : ∀ (code : ℕ) (hor₂ : List (ℕ × ℕ)) (rlist₂ : List (V × ℕ × ℕ))
          (rep : List (ℕ × ℕ) × List (ℕ × ℕ)),
          code < 512 → fullAut code 18 = 18 → rep ∈ orbitsT1 →
          mapsEdgeSet (fullAut code) rep.1 hor₂ = true →
          mapsEdgeSet (fullAut code) rep.2 (rlist₂.map Prod.snd) = true →
          (∀ d ∈ hor₂, G.Adj (f₂ d.1) (f₂ d.2)) →
          (∀ a b, 10 ≤ a → a < b → b < 22 → G.Adj (f₂ a) (f₂ b) → (a, b) ∈ hor₂) →
          (rlist₂.map Prod.fst).Nodup →
          (∀ t ∈ rlist₂, G.dist x t.1 = 4 ∧ 10 ≤ t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 22 ∧
            G.Adj t.1 (f₂ t.2.1) ∧ G.Adj t.1 (f₂ t.2.2)) →
          (∀ r, G.dist x r = 4 → 2 ≤ nbrAt G x r 3 → r ∈ rlist₂.map Prod.fst) → False := by
        intro code hor₂ rlist₂ rep hcode_lt hfix18 hrep_mem hmap_h hmap_f hh2_adj hh2_all
          hr2_nd hr2_v hr2_all
        obtain ⟨hh_nd, hh_v, hf_nd, hf_v, hlen42⟩ := orbitsT1_spec rep hrep_mem
        let f := f₂ ∘ fullAut code
        have hT : IsTree G x f := hT₂.comp (isAut_fullAut code)
        have hf_1 : f 1 = f₁ 1 := by
          change f₂ (fullAut code 1) = f₁ 1; rw [(fullAut_fix_all hcode_lt).1, hf2_1]
        have hf_18 : f 18 = h' := by
          change f₂ (fullAut code 18) = h'; rw [hfix18, hf2_18]
        obtain ⟨hh_adj, hh_all⟩ := horiz_transfer hT₂ (isAut_fullAut code) hmap_h hh_v hh2_adj hh2_all
        obtain ⟨rlist₃, hrmap₃, hrnd₃, hrv₃, hrall₃⟩ :=
          fold_transfer hT₂ (isAut_fullAut code) hf_v hr2_nd hr2_v hr2_all hmap_f hf_nd H'.no4
        have hflen : rlist₃.length = rep.2.length := by
          have := congrArg List.length hrmap₃; simpa using this
        have hdeg_f : ∀ l, 10 ≤ l → l < 22 → G.degree (f l) = 3 + excessOf [(18, 1)] l := by
          intro l hl hl'
          by_cases h18l : l = 18
          · subst h18l; rw [hf_18, H'.dh]; decide
          · rw [H'.cubic (f l) (fun e => h18l (hT.inj l hl' 18 (by decide) (e.trans hf_18.symm)))
              (fun e => by have := (hT.dists_three hl hl').1; rw [e] at this; omega)]
            have hex0 : excessOf [(18, 1)] l = 0 := by
              simp [excessOf, Ne.symm h18l]
            rw [hex0]
        obtain ⟨-, g, hgt, hErange, hE, hCl, hfar, hRim⟩ :=
          TreeChart.exists_labels hc hT (n := 42) (near := [(18, 1)])
            (hor := rep.1) (rlist := rlist₃) hdeg_f hh_nd hh_v hh_adj hh_all
            hrnd₃ hrv₃ (fun r dr => nbrAt_le_two_of_tree hc hT H'.no4 H'.no8 dr) hrall₃
            (by rw [hflen, hrmap₃]; exact hlen42)
        rw [hrmap₃] at hErange hE hCl
        obtain ⟨pk, hpk1, hpk2, hgpk, hpk_br⟩ := hRim k' dk'
        rw [hrmap₃] at hpk_br
        obtain ⟨uk, huk1, huk2, huk_anc, huk_adj⟩ :=
          exists_branch1_parent hc hT dk' (by rw [hf_1]; exact d1k)
        have hpk_mem : pk ∈ branchRim 42 [(18, 1)] rep.1 rep.2 1 := by
          unfold branchRim
          rw [List.mem_filter]
          refine ⟨List.mem_map.mpr ⟨pk - 22, List.mem_range.mpr (by omega), by omega⟩, ?_⟩
          rw [decide_eq_true_eq, hpk_br uk huk1 huk2 huk_adj, huk_anc]
        exact H'.false_of_chart_labels_init0 g hErange hE hCl hfar (by decide) hpk2
          ((hgt 18 (by decide)).trans hf_18) hgpk (CertsT1.refuted rep.1 rep.2 hrep_mem pk hpk_mem)
      -- Since `(14, 18)` is a horizontal edge, `2 ≤ horiz G x 3`; `h₃` is even, `h₃ + b₄ = 5`.
      have h2_ge : 2 ≤ horiz G x 3 := by
        have := two_mul_le_horiz_of_tree hc hT₂ (es := [(14, 18)]) (by simp)
          (by intro e he; simp at he; subst he; exact ⟨by omega, by omega, by omega, ha14_18⟩)
        simpa using this
      obtain ⟨mh, hmh⟩ := even_horiz (G := G) x 3
      by_cases h4 : horiz G x 3 = 4
      · -- `(h₃, b₄) = (4, 1)`: second horizontal edge `(a, b) ≠ (14, 18)` and unique fold `fp`.
        have b4 : surplus G x 4 = 1 := by omega
        obtain ⟨a, b, ha, hab, hb', hnm, ha_ab⟩ :=
          exists_new_horiz hc hT₂ (es := [(14, 18)]) (by simp)
            (by intro e he; simp at he; subst he; exact ⟨by omega, by omega, by omega, ha14_18⟩)
            (by simp; omega)
        have hne14 : (a, b) ≠ (14, 18) := by simpa using hnm
        obtain ⟨r, dr, hr2, hruniq⟩ := surplus_one_unique hc (rfl : 4 = 3 + 1) b4
        obtain ⟨fp, hfp_mem, af1, af2⟩ := extract_fold_pair hc hT₂ H'.no4 H'.no8 dr (by omega)
        have hfp_v := validFolds_spec fp hfp_mem
        have hfeas : isFeas [(18, 1)] [(14, 18), (a, b)] [fp] = true :=
          isFeas_of_tree hT₂ (rlist := [(r, fp)]) hdeg₂
            (by simp [hne14.symm])
            (by intro e he; simp at he; rcases he with rfl | rfl
                · exact ⟨by omega, by omega, by omega, ha14_18⟩
                · exact ⟨ha, hab, hb', ha_ab⟩)
            (by simp)
            (by intro t ht; simp at ht; subst ht; exact ⟨dr, hfp_v.1, hfp_v.2.1, hfp_v.2.2.1, af1, af2⟩)
        have hl := lookupT1_2h1f_ok a (mem_parents_iff.mpr ⟨ha, by omega⟩)
          b (mem_parents_iff.mpr ⟨by omega, hb'⟩) hab hne14 fp hfp_mem hfeas
        rcases hres : lookupT1_2h1f a b fp.1 fp.2 with ⟨code, rep⟩
        rw [hres] at hl
        obtain ⟨hcode_lt, hfix18, hrep_mem, hmap_h, hmap_f⟩ := hl
        have hh2_all := all_horiz_of_eq hc hT₂ (es := [(14, 18), (a, b)]) (by simp [hne14.symm])
          (by intro e he; simp at he; rcases he with rfl | rfl
              · exact ⟨by omega, by omega, by omega, ha14_18⟩
              · exact ⟨ha, hab, hb', ha_ab⟩) (by simp; omega)
        exact finish_t1 code [(14, 18), (a, b)] [(r, fp)] rep hcode_lt hfix18 hrep_mem hmap_h
          (by simpa using hmap_f)
          (by intro d hd; simp at hd; rcases hd with rfl | rfl; exact ha14_18; exact ha_ab)
          hh2_all (by simp)
          (by intro t ht; simp at ht; subst ht; exact ⟨dr, hfp_v.1, hfp_v.2.1, hfp_v.2.2.1, af1, af2⟩)
          (fun r' dr' nr' => by
            simp only [List.map_cons, List.map_nil, List.mem_singleton]
            by_contra hne; have := hruniq r' dr' hne; omega)
      · -- `(h₃, b₄) = (2, 3)`: unique horizontal `(14, 18)` and 3 distinct folds.
        have h2' : horiz G x 3 = 2 := by omega
        have b4 : surplus G x 4 = 3 := by omega
        obtain ⟨r₁, dr₁, n₁⟩ := exists_two_le_nbrAt (G := G) (x := x) (i := 3) (j := 4) rfl (by omega)
        have hle₁ := nbrAt_le_two_of_tree hc hT₂ H'.no4 H'.no8 dr₁
        obtain ⟨r₂, hr12, dr₂, n₂⟩ := exists_second (rfl : 4 = 3 + 1) dr₁ (by omega) (by omega)
        have hle₂ := nbrAt_le_two_of_tree hc hT₂ H'.no4 H'.no8 dr₂
        -- Extract the 3rd fold vertex `r₃ ∉ {r₁, r₂}`.
        obtain ⟨r₃, hr31, hr32, dr₃, n₃⟩ :
            ∃ r₃, r₃ ≠ r₁ ∧ r₃ ≠ r₂ ∧ G.dist x r₃ = 4 ∧ 2 ≤ nbrAt G x r₃ 3 := by
          by_contra hno3
          push Not at hno3
          have hsub : layer G x 4 ⊆ {r₁, r₂} ∪ (layer G x 4).filter (fun w => w ≠ r₁ ∧ w ≠ r₂) := by
            intro w hw
            by_cases h1w : w = r₁
            · exact mem_union_left _ (by simp [h1w])
            by_cases h2w : w = r₂
            · exact mem_union_left _ (by simp [h2w])
            exact mem_union_right _ (mem_filter.mpr ⟨hw, h1w, h2w⟩)
          have hdisj : Disjoint ({r₁, r₂} : Finset V)
              ((layer G x 4).filter (fun w => w ≠ r₁ ∧ w ≠ r₂)) := by
            rw [Finset.disjoint_left]; intro w hw1 hw2
            rw [mem_filter] at hw2; simp only [mem_insert, mem_singleton] at hw1
            rcases hw1 with rfl | rfl; exact hw2.2.1 rfl; exact hw2.2.2 rfl
          have hsum_le := sum_le_sum_of_subset (f := fun w => nbrAt G x w 3 - 1) hsub
          have hsum_0 : ∑ w ∈ (layer G x 4).filter (fun w => w ≠ r₁ ∧ w ≠ r₂),
              (nbrAt G x w 3 - 1) = 0 := sum_eq_zero fun w hw => by
            rw [mem_filter] at hw
            have := hno3 w hw.2.1 hw.2.2 (mem_layer.mp hw.1); omega
          rw [sum_union hdisj, sum_pair hr12.symm, hsum_0, add_zero] at hsum_le
          unfold surplus at b4
          change ∑ v ∈ layer G x 4, (nbrAt G x v 3 - 1) = 3 at b4
          omega
        have hr_all_3 : ∀ r, G.dist x r = 4 → 2 ≤ nbrAt G x r 3 → r = r₁ ∨ r = r₂ ∨ r = r₃ := by
          intro r dr nr
          by_contra hnm; simp only [not_or] at hnm
          have hsub : ({r₁, r₂, r₃, r} : Finset V) ⊆ layer G x 4 := by
            intro w hw; simp only [mem_insert, mem_singleton, mem_layer] at hw ⊢
            rcases hw with rfl | rfl | rfl | rfl <;> assumption
          have hsum := sum_le_sum_of_subset (f := fun w => nbrAt G x w 3 - 1) hsub
          rw [sum_insert (by simp [hr12.symm, hr31.symm, Ne.symm hnm.1]),
            sum_insert (by simp [hr32.symm, Ne.symm hnm.2.1]),
            sum_insert (by simp [Ne.symm hnm.2.2]), sum_singleton] at hsum
          unfold surplus at b4
          change ∑ v ∈ layer G x 4, (nbrAt G x v 3 - 1) = 3 at b4; omega
        obtain ⟨e₁, he₁, a₁1, a₁2⟩ := extract_fold_pair hc hT₂ H'.no4 H'.no8 dr₁ n₁
        obtain ⟨e₂, he₂, a₂1, a₂2⟩ := extract_fold_pair hc hT₂ H'.no4 H'.no8 dr₂ n₂
        obtain ⟨e₃, he₃, a₃1, a₃2⟩ := extract_fold_pair hc hT₂ H'.no4 H'.no8 dr₃ n₃
        have he_ne : ∀ {ra rb : V} {ea eb : ℕ × ℕ}, ra ≠ rb → ea ∈ validFolds →
            G.Adj ra (f₂ ea.1) → G.Adj ra (f₂ ea.2) →
            G.Adj rb (f₂ eb.1) → G.Adj rb (f₂ eb.2) → ea ≠ eb :=
            fun {_ _ ea _} hrab hea aa1 aa2 ab1 ab2 heq => by
          rw [← heq] at ab1 ab2
          have hv := validFolds_spec ea hea
          exact fold_pair_ne hT₂ H'.no4 hrab (by omega) hv.2.2.1 (by omega) aa1 aa2 ab1 ab2
        have he12 := he_ne hr12.symm he₁ a₁1 a₁2 a₂1 a₂2
        have he13 := he_ne hr31.symm he₁ a₁1 a₁2 a₃1 a₃2
        have he23 := he_ne hr32.symm he₂ a₂1 a₂2 a₃1 a₃2
        obtain ⟨i₁, hi₁⟩ := fold_idx_spec he₁
        obtain ⟨i₂, hi₂⟩ := fold_idx_spec he₂
        obtain ⟨i₃, hi₃⟩ := fold_idx_spec he₃
        have hi12 : validFolds.idxOf e₁ ≠ validFolds.idxOf e₂ :=
          fun h => he12 (hi₁.symm.trans ((congrArg (fun m => validFolds.getD m (10, 12)) h).trans hi₂))
        have hi13 : validFolds.idxOf e₁ ≠ validFolds.idxOf e₃ :=
          fun h => he13 (hi₁.symm.trans ((congrArg (fun m => validFolds.getD m (10, 12)) h).trans hi₃))
        have hi23 : validFolds.idxOf e₂ ≠ validFolds.idxOf e₃ :=
          fun h => he23 (hi₂.symm.trans ((congrArg (fun m => validFolds.getD m (10, 12)) h).trans hi₃))
        have hh2_all := all_horiz_of_eq hc hT₂ (es := [(14, 18)]) (by simp)
          (by intro e he; simp at he; subst he; exact ⟨by omega, by omega, by omega, ha14_18⟩)
          (by simp; omega)
        have run_3f : ∀ (ra rb rc : V) (ia ib ic : ℕ),
            ra ≠ rb → ra ≠ rc → rb ≠ rc →
            ia < 12 → ib < 12 → ic < 12 → ia < ib → ib < ic →
            G.dist x ra = 4 → G.dist x rb = 4 → G.dist x rc = 4 →
            let ea := validFolds.getD ia (10, 12)
            let eb := validFolds.getD ib (10, 12)
            let ec := validFolds.getD ic (10, 12)
            ea ∈ validFolds → eb ∈ validFolds → ec ∈ validFolds →
            G.Adj ra (f₂ ea.1) → G.Adj ra (f₂ ea.2) →
            G.Adj rb (f₂ eb.1) → G.Adj rb (f₂ eb.2) →
            G.Adj rc (f₂ ec.1) → G.Adj rc (f₂ ec.2) →
            (∀ r, G.dist x r = 4 → 2 ≤ nbrAt G x r 3 → r ∈ ([ra, rb, rc] : List V)) → False := by
          intro ra rb rc ia ib ic hrab hrac hrbc hia hib hic hiab hibc dra drb drc ea eb ec
            hea heb hec aa1 aa2 ab1 ab2 ac1 ac2 hrall'
          have hva := validFolds_spec ea hea
          have hvb := validFolds_spec eb heb
          have hvc := validFolds_spec ec hec
          have hfeas : isFeas [(18, 1)] [(14, 18)] [ea, eb, ec] = true :=
            isFeas_of_tree hT₂ (rlist := [(ra, ea), (rb, eb), (rc, ec)]) hdeg₂ (by simp)
              (by intro e he; simp at he; subst he; exact ⟨by omega, by omega, by omega, ha14_18⟩)
              (by simp [hrab, hrac, hrbc])
              (by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl
                  · exact ⟨dra, hva.1, hva.2.1, hva.2.2.1, aa1, aa2⟩
                  · exact ⟨drb, hvb.1, hvb.2.1, hvb.2.2.1, ab1, ab2⟩
                  · exact ⟨drc, hvc.1, hvc.2.1, hvc.2.2.1, ac1, ac2⟩)
          have hl := lookupT1_1h3f_ok ia (List.mem_range.mpr hia) ib (List.mem_range.mpr hib)
            ic (List.mem_range.mpr hic) hiab hibc hfeas
          rcases hres : lookupT1_1h3f ia ib ic with ⟨code, rep⟩
          rw [hres] at hl
          obtain ⟨hcode_lt, hfix18, hrep_mem, hmap_h, hmap_f⟩ := hl
          exact finish_t1 code [(14, 18)] [(ra, ea), (rb, eb), (rc, ec)] rep hcode_lt hfix18
            hrep_mem hmap_h (by simpa [ea, eb, ec] using hmap_f)
            (by intro d hd; simp at hd; subst hd; exact ha14_18) hh2_all
            (by simp [hrab, hrac, hrbc])
            (by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl
                · exact ⟨dra, hva.1, hva.2.1, hva.2.2.1, aa1, aa2⟩
                · exact ⟨drb, hvb.1, hvb.2.1, hvb.2.2.1, ab1, ab2⟩
                · exact ⟨drc, hvc.1, hvc.2.1, hvc.2.2.1, ac1, ac2⟩)
            (by simpa using hrall')
        -- Sort `(i₁, i₂, i₃)` into strictly increasing order (6 permutations).
        rcases lt_or_gt_of_ne hi12 with h12 | h21
        · rcases lt_or_gt_of_ne hi23 with h23 | h32
          · exact run_3f r₁ r₂ r₃ _ _ _ hr12.symm hr31.symm hr32.symm i₁ i₂ i₃ h12 h23 dr₁ dr₂ dr₃
              (by rwa [hi₁]) (by rwa [hi₂]) (by rwa [hi₃]) (by rwa [hi₁]) (by rwa [hi₁])
              (by rwa [hi₂]) (by rwa [hi₂]) (by rwa [hi₃]) (by rwa [hi₃])
              (fun r dr nr => by rcases hr_all_3 r dr nr with rfl | rfl | rfl <;> simp)
          · rcases lt_or_gt_of_ne hi13 with h13 | h31
            · exact run_3f r₁ r₃ r₂ _ _ _ hr31.symm hr12.symm hr32 i₁ i₃ i₂ h13 h32 dr₁ dr₃ dr₂
                (by rwa [hi₁]) (by rwa [hi₃]) (by rwa [hi₂]) (by rwa [hi₁]) (by rwa [hi₁])
                (by rwa [hi₃]) (by rwa [hi₃]) (by rwa [hi₂]) (by rwa [hi₂])
                (fun r dr nr => by rcases hr_all_3 r dr nr with rfl | rfl | rfl <;> simp)
            · exact run_3f r₃ r₁ r₂ _ _ _ hr31 hr32 hr12.symm i₃ i₁ i₂ h31 h12 dr₃ dr₁ dr₂
                (by rwa [hi₃]) (by rwa [hi₁]) (by rwa [hi₂]) (by rwa [hi₃]) (by rwa [hi₃])
                (by rwa [hi₁]) (by rwa [hi₁]) (by rwa [hi₂]) (by rwa [hi₂])
                (fun r dr nr => by rcases hr_all_3 r dr nr with rfl | rfl | rfl <;> simp)
        · rcases lt_or_gt_of_ne hi13 with h13 | h31
          · exact run_3f r₂ r₁ r₃ _ _ _ hr12 hr32.symm hr31.symm i₂ i₁ i₃ h21 h13 dr₂ dr₁ dr₃
              (by rwa [hi₂]) (by rwa [hi₁]) (by rwa [hi₃]) (by rwa [hi₂]) (by rwa [hi₂])
              (by rwa [hi₁]) (by rwa [hi₁]) (by rwa [hi₃]) (by rwa [hi₃])
              (fun r dr nr => by rcases hr_all_3 r dr nr with rfl | rfl | rfl <;> simp)
          · rcases lt_or_gt_of_ne hi23 with h23 | h32
            · exact run_3f r₂ r₃ r₁ _ _ _ hr32.symm hr12 hr31 i₂ i₃ i₁ h23 h31 dr₂ dr₃ dr₁
                (by rwa [hi₂]) (by rwa [hi₃]) (by rwa [hi₁]) (by rwa [hi₂]) (by rwa [hi₂])
                (by rwa [hi₃]) (by rwa [hi₃]) (by rwa [hi₁]) (by rwa [hi₁])
                (fun r dr nr => by rcases hr_all_3 r dr nr with rfl | rfl | rfl <;> simp)
            · exact run_3f r₃ r₂ r₁ _ _ _ hr32 hr31 hr12 i₃ i₂ i₁ h32 h21 dr₃ dr₂ dr₁
                (by rwa [hi₃]) (by rwa [hi₂]) (by rwa [hi₁]) (by rwa [hi₃]) (by rwa [hi₃])
                (by rwa [hi₂]) (by rwa [hi₂]) (by rwa [hi₁]) (by rwa [hi₁])
                (fun r dr nr => by rcases hr_all_3 r dr nr with rfl | rfl | rfl <;> simp)
    -- Dispatch `t(x) = 1` on which hub is at distance 3 from `x`.
    rcases ht x hxh hxk with exh | exk
    · have exk4 : G.dist x k = 4 := by
        have := H.diam.2 x k
        have hne3 : G.dist x k ≠ 3 := fun ek => by
          have hsub : ({h, k} : Finset V) ⊆ layer G x 3 := by
            intro u hu; simp only [mem_insert, mem_singleton, mem_layer] at hu ⊢
            rcases hu with rfl | rfl <;> assumption
          have hs := sum_le_sum_of_subset (f := fun u => G.degree u - 3) hsub
          rw [sum_pair H.ne, H.dh, H.dk] at hs; omega
        rw [SimpleGraph.dist_comm] at hxk; omega
      exact run_t1 H exh exk4 hyh hzh (ht y hyh hyk) (ht z hzh hzk)
    · have exh4 : G.dist x h = 4 := by
        have := H.diam.2 x h
        have hne3 : G.dist x h ≠ 3 := fun eh => by
          have hsub : ({h, k} : Finset V) ⊆ layer G x 3 := by
            intro u hu; simp only [mem_insert, mem_singleton, mem_layer] at hu ⊢
            rcases hu with rfl | rfl <;> assumption
          have hs := sum_le_sum_of_subset (f := fun u => G.degree u - 3) hsub
          rw [sum_pair H.ne, H.dh, H.dk] at hs; omega
        rw [SimpleGraph.dist_comm] at hxh; omega
      exact run_t1 H.symm exk exh4 hyk hzk (ht y hyh hyk).symm (ht z hzh hzk).symm

end Hyp

end MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour42
