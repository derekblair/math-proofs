import MathProofs.ErdosGyarfas.DiameterFour.MergedTree
import MathProofs.ErdosGyarfas.DiameterFour.TreeChart

/-!
# Generic merged-tree charts (`b₃ = 1`) with layer-three excess, horizontals, and folds

Given a merged tree `IsMTree G x f` on labels `0..20` (`MergedTree`), where `10` is the unique
layer-three vertex with two parents (`4` and `6`), any specification of:

* `near : List (ℕ × ℕ)`: degree excess `(l, d - 3)` on `10..20`;
* `hor : List (ℕ × ℕ)`: horizontal edges `(a, b)` with `10 ≤ a < b < 21`;
* `folds : List (ℕ × ℕ)`: rim-fold parent pairs `(u, v)` with `11 ≤ u < v < 21`;

defines a chart edge list `MergedChart.E near hor folds` on `n` vertices where `0..20` are closed
(`mcl := List.range 21`), `21..21 + folds.length - 1` are the fold vertices, and
`21 + folds.length..n - 1` are the unique-parent rim vertices (`freshSlots`).
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.MergedChart

open SimpleGraph Finset MergedTree TreeChart

universe u

/-- Layer-three labels `10..20` of the merged tree. -/
def mparents : List ℕ := (List.range 11).map (· + 10)

/-- Closed labels `0..20` of the merged tree. -/
def mcl : List ℕ := List.range 21

/-- Base parent count of a layer-three label in `mtree`: `2` for `10`, `1` for `11..20`. -/
def basePar (l : ℕ) : ℕ := if l = 10 then 2 else 1

/-- Number of unique-parent rim children of layer-three label `l`. -/
def freshCap (near : List (ℕ × ℕ)) (hor folds : List (ℕ × ℕ)) (l : ℕ) : ℕ :=
  (if l = 10 then 1 else 2) + excessOf near l - pairDeg hor l - pairDeg folds l

/-- Ordered list of `(parent, slotIndex)` pairs for unique-parent rim vertices. -/
def freshSlots (near : List (ℕ × ℕ)) (hor folds : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  mparents.flatMap fun l => (List.range (freshCap near hor folds l)).map (l, ·)

/-- Rim edges from fold vertices `21..21 + folds.length - 1`. -/
def foldEdges (folds : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  folds.zipIdx.flatMap fun ⟨(u, v), k⟩ => [(u, 21 + k), (v, 21 + k)]

/-- Rim edges from fresh (unique-parent) vertices `21 + folds.length..`. -/
def freshEdges (near : List (ℕ × ℕ)) (hor folds : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (freshSlots near hor folds).zipIdx.map fun ⟨(l, _), k⟩ => (l, 21 + folds.length + k)

/-- Full merged-tree chart edge list. -/
def E (near : List (ℕ × ℕ)) (hor folds : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  mtree ++ hor ++ foldEdges folds ++ freshEdges near hor folds

theorem mem_mparents_iff {l : ℕ} : l ∈ mparents ↔ 10 ≤ l ∧ l < 21 := by
  simp only [mparents, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩; omega
  · intro ⟨h1, h2⟩; exact ⟨l - 10, by omega, by omega⟩

theorem mem_freshSlots_iff {near hor folds : List (ℕ × ℕ)} {l j : ℕ} :
    (l, j) ∈ freshSlots near hor folds ↔ 10 ≤ l ∧ l < 21 ∧ j < freshCap near hor folds l := by
  simp only [freshSlots, List.mem_flatMap, List.mem_map, List.mem_range, mem_mparents_iff]
  constructor
  · rintro ⟨l', ⟨h1, h2⟩, j', hj', h⟩
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    exact ⟨h1, h2, hj'⟩
  · rintro ⟨h1, h2, hj⟩
    exact ⟨l, ⟨h1, h2⟩, j, hj, rfl⟩

theorem nodup_freshSlots (near hor folds : List (ℕ × ℕ)) :
    (freshSlots near hor folds).Nodup := by
  unfold freshSlots
  rw [List.nodup_flatMap]
  refine ⟨fun l _ => (List.nodup_range).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
  have hp : mparents.Nodup := List.nodup_range.map (fun _ _ h => by omega)
  refine hp.imp_of_mem fun {a b} _ _ hab s hsa hsb => ?_
  simp only [List.mem_map] at hsa hsb
  obtain ⟨_, _, rfl⟩ := hsa
  obtain ⟨_, _, h⟩ := hsb
  exact hab (Prod.mk.inj h).1.symm

/-- **Generic merged-tree chart labelling.** Given `IsMTree G x f`, complete lists of layer-three
horizontal edges `hor` and rim folds `rlist`, builds a chart labelling `g : ℕ → V` for
`E near hor folds` of order `n = 21 + rlist.length + (freshSlots).length`, and locates the unique
rim child of `10` (when `freshCap 10 = 1`) at label `21 + rlist.length`. -/
theorem exists_labels {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : V} {f : ℕ → V} (hc : G.Connected) (hM : IsMTree G x f)
    {n : ℕ} {near hor : List (ℕ × ℕ)} {rlist : List (V × ℕ × ℕ)}
    (hdeg : ∀ l, 10 ≤ l → l < 21 → G.degree (f l) = 3 + excessOf near l)
    (hhor_nodup : hor.Nodup)
    (hhor_valid : ∀ e ∈ hor, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 21)
    (hhor_adj : ∀ e ∈ hor, G.Adj (f e.1) (f e.2))
    (hhor_all : ∀ a b, 10 ≤ a → a < b → b < 21 → G.Adj (f a) (f b) → (a, b) ∈ hor)
    (hr_nodup : (rlist.map Prod.fst).Nodup)
    (hr_valid : ∀ t ∈ rlist, G.dist x t.1 = 4 ∧ 11 ≤ t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 21 ∧
      G.Adj t.1 (f t.2.1) ∧ G.Adj t.1 (f t.2.2))
    (hr_le2 : ∀ r, G.dist x r = 4 → nbrAt G x r 3 ≤ 2)
    (hn : 21 + rlist.length + (freshSlots near hor (rlist.map Prod.snd)).length = n) :
    let folds := rlist.map Prod.snd
    ∃ g : ℕ → V, (∀ i < 21, g i = f i) ∧
      (∀ e ∈ E near hor folds, e.1 < n ∧ e.2 < n) ∧
      (∀ e ∈ E near hor folds, G.Adj (g e.1) (g e.2)) ∧
      (∀ i ∈ mcl, ∀ w, G.Adj (g i) w →
        ∃ j, ((i, j) ∈ E near hor folds ∨ (j, i) ∈ E near hor folds) ∧ w = g j) ∧
      (∀ i < n, i ∉ mcl → 4 ≤ G.dist (g 0) (g i)) ∧
      (∀ w, G.dist x w = 4 → ∃ i, 21 ≤ i ∧ i < n ∧ g i = w) ∧
      (∀ w, G.dist x w = 4 → G.Adj (f 10) w → freshCap near hor folds 10 = 1 →
        g (21 + folds.length) = w) := by
  classical
  set folds := rlist.map Prod.snd
  have hflen : folds.length = rlist.length := List.length_map ..
  have hr_parents : ∀ t ∈ rlist, ∀ l, 10 ≤ l → l < 21 → G.Adj t.1 (f l) →
      l = t.2.1 ∨ l = t.2.2 := by
    intro t ht l hl hl' hal
    obtain ⟨dr, hu1, huv, hv2, au, av⟩ := hr_valid t ht
    have hle := hr_le2 t.1 dr
    by_contra hne
    rw [not_or] at hne
    have d1 : G.dist x (f t.2.1) = 3 := hM.dist_three (by omega) (by omega)
    have d2 : G.dist x (f t.2.2) = 3 := hM.dist_three (by omega) hv2
    have dl : G.dist x (f l) = 3 := hM.dist_three hl hl'
    have n12 : f t.2.1 ≠ f t.2.2 := fun e => by have := hM.inj _ (by omega) _ hv2 e; omega
    have n1l : f t.2.1 ≠ f l := fun e => hne.1 (hM.inj _ (by omega) _ hl' e).symm
    have n2l : f t.2.2 ≠ f l := fun e => hne.2 (hM.inj _ hv2 _ hl' e).symm
    have h3 := three_le_nbrAt d1 d2 dl au av hal n12 n1l n2l
    omega
  let Fset : Finset V := (rlist.map Prod.fst).toFinset
  let HorN (l : ℕ) : Finset V :=
    ((hor.filter fun e => e.1 = l ∨ e.2 = l).map fun e => if e.1 = l then f e.2 else f e.1).toFinset
  let FoldN (l : ℕ) : Finset V :=
    ((rlist.filter fun t => t.2.1 = l ∨ t.2.2 = l).map Prod.fst).toFinset
  let Fresh (l : ℕ) : Finset V := (G.neighborFinset (f l)).filter fun w => G.dist x w = 4 ∧ w ∉ Fset
  have hHor_card : ∀ l, 10 ≤ l → l < 21 → #(HorN l) = pairDeg hor l := by
    intro l hl hl'
    unfold HorN pairDeg
    rw [List.toFinset_card_of_nodup]
    · exact List.length_map ..
    · refine (hhor_nodup.filter _).map_on ?_
      intro e₁ he₁ e₂ he₂ heq
      rw [List.mem_filter] at he₁ he₂
      have hv1 := hhor_valid e₁ he₁.1
      have hv2 := hhor_valid e₂ he₂.1
      have h1 : e₁.1 = l ∨ e₁.2 = l := by simpa using he₁.2
      have h2 : e₂.1 = l ∨ e₂.2 = l := by simpa using he₂.2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · simp only [h1, h2, ↓reduceIte] at heq
        exact Prod.ext (h1.trans h2.symm) (hM.inj _ hv1.2.2 _ hv2.2.2 heq)
      · have hne2 : e₂.1 ≠ l := by omega
        simp only [h1, hne2, ↓reduceIte] at heq
        have := hM.inj _ hv1.2.2 _ (by omega) heq; omega
      · have hne1 : e₁.1 ≠ l := by omega
        simp only [hne1, h2, ↓reduceIte] at heq
        have := hM.inj _ (by omega) _ hv2.2.2 heq; omega
      · have hne1 : e₁.1 ≠ l := by omega
        have hne2 : e₂.1 ≠ l := by omega
        simp only [hne1, hne2, ↓reduceIte] at heq
        exact Prod.ext (hM.inj _ (by omega) _ (by omega) heq) (h1.trans h2.symm)
  have hFold_card : ∀ l, #(FoldN l) = pairDeg folds l := by
    intro l
    unfold FoldN pairDeg folds
    have hnd : ((rlist.filter fun t => t.2.1 = l ∨ t.2.2 = l).map Prod.fst).Nodup :=
      hr_nodup.sublist ((List.filter_sublist).map Prod.fst)
    rw [List.toFinset_card_of_nodup hnd, List.length_map, List.filter_map]
    simp [Function.comp_def]
  have hHor_mem : ∀ {l}, 10 ≤ l → l < 21 → ∀ {w},
      w ∈ HorN l ↔ G.Adj (f l) w ∧ G.dist x w = 3 := by
    intro l hl hl' w
    simp only [HorN, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨e, ⟨he, h1 | h1⟩, rfl⟩
      · have hv := hhor_valid e he
        simp only [h1, ↓reduceIte]
        exact ⟨h1 ▸ hhor_adj e he, hM.dist_three (by omega) hv.2.2⟩
      · have hv := hhor_valid e he
        have hne : e.1 ≠ l := by omega
        simp only [hne, ↓reduceIte]
        exact ⟨(h1 ▸ hhor_adj e he).symm, hM.dist_three hv.1 (by omega)⟩
    · rintro ⟨hadj, dw⟩
      obtain ⟨j, hj, hj', rfl⟩ := hM.cover₃ hc dw
      have hlj : l ≠ j := fun e => G.irrefl (e ▸ hadj)
      rcases lt_or_gt_of_ne hlj with hlt | hgt
      · exact ⟨(l, j), ⟨hhor_all l j hl hlt hj' hadj, Or.inl rfl⟩, by simp⟩
      · exact ⟨(j, l), ⟨hhor_all j l hj hgt hl' hadj.symm, Or.inr rfl⟩,
          by simp [Nat.ne_of_lt hgt]⟩
  have hFold_mem : ∀ {l}, 10 ≤ l → l < 21 → ∀ {w},
      w ∈ FoldN l ↔ G.Adj (f l) w ∧ G.dist x w = 4 ∧ w ∈ Fset := by
    intro l hl hl' w
    simp only [FoldN, Fset, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨t, ⟨ht, h1 | h1⟩, rfl⟩
      · obtain ⟨dr, -, -, -, au, -⟩ := hr_valid t ht
        exact ⟨h1 ▸ au.symm, dr, ⟨t, ht, rfl⟩⟩
      · obtain ⟨dr, -, -, -, -, av⟩ := hr_valid t ht
        exact ⟨h1 ▸ av.symm, dr, ⟨t, ht, rfl⟩⟩
    · rintro ⟨hadj, -, t, ht, rfl⟩
      exact ⟨t, ⟨ht, (hr_parents t ht l hl hl' hadj.symm).imp Eq.symm Eq.symm⟩, rfl⟩
  have hFresh_card : ∀ l, 10 ≤ l → l < 21 → #(Fresh l) = freshCap near hor folds l := by
    intro l hl hl'
    let ParS : Finset V := if l = 10 then {f 4, f 6} else {f (mpar l)}
    have hPar_card : #ParS = basePar l := by
      unfold ParS basePar
      split_ifs
      · exact card_pair (hM.ne (by decide) (by decide) (by decide))
      · exact card_singleton _
    have hPar_mem : ∀ w, w ∈ ParS ↔ G.Adj (f l) w ∧ G.dist x w = 2 := by
      intro w
      unfold ParS
      split_ifs with h10
      · subst h10
        simp only [mem_insert, mem_singleton]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨(hM.adj 10 (by decide) (by decide)).symm, hM.dist 4 (by decide)⟩
          · exact ⟨hM.adj₂.symm, hM.dist 6 (by decide)⟩
        · rintro ⟨hw, h2⟩; exact hM.two w hw h2
      · simp only [mem_singleton]
        have hl11 : 11 ≤ l := by omega
        have hmp : mpar l < 21 := by have := mpar_lt l hl' (by omega); omega
        have hdp : G.dist x (f (mpar l)) = 2 := by
          rw [hM.dist _ hmp]
          have := mlayer_par l hl' (by omega)
          have := lay_three l hl' hl
          omega
        constructor
        · rintro rfl; exact ⟨(hM.adj l (by omega) hl').symm, hdp⟩
        · rintro ⟨hw, h2⟩; exact hM.up l hl11 hl' w hw h2
    have hdl : G.dist x (f l) = 3 := hM.dist_three hl hl'
    have hunion : G.neighborFinset (f l) = (ParS ∪ HorN l) ∪ (FoldN l ∪ Fresh l) := by
      ext w
      simp only [mem_neighborFinset, mem_union, hPar_mem, hHor_mem hl hl',
        hFold_mem hl hl', Fresh, mem_filter]
      constructor
      · intro hw
        have hd := dist_adj_le hc x hw
        by_cases h2 : G.dist x w = 2
        · exact Or.inl (Or.inl ⟨hw, h2⟩)
        by_cases h3 : G.dist x w = 3
        · exact Or.inl (Or.inr ⟨hw, h3⟩)
        · have h4 : G.dist x w = 4 := by omega
          by_cases hf : w ∈ Fset
          · exact Or.inr (Or.inl ⟨hw, h4, hf⟩)
          · exact Or.inr (Or.inr ⟨hw, h4, hf⟩)
      · rintro ((⟨hw, -⟩ | ⟨hw, -⟩) | (⟨hw, -⟩ | ⟨hw, -⟩)) <;> exact hw
    have hd1 : Disjoint ParS (HorN l) := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      rw [hPar_mem] at hw1; rw [hHor_mem hl hl'] at hw2; omega
    have hd2 : Disjoint (FoldN l) (Fresh l) := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      rw [hFold_mem hl hl'] at hw1; simp only [Fresh, mem_filter] at hw2
      exact hw2.2.2 hw1.2.2
    have hd3 : Disjoint (ParS ∪ HorN l) (FoldN l ∪ Fresh l) := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      simp only [mem_union, hPar_mem, hHor_mem hl hl', hFold_mem hl hl', Fresh, mem_filter] at hw1 hw2
      rcases hw1 with ⟨-, h2⟩ | ⟨-, h3⟩ <;> rcases hw2 with ⟨-, h4, -⟩ | ⟨-, h4, -⟩ <;> omega
    have hcard : G.degree (f l) = basePar l + pairDeg hor l + pairDeg folds l + #(Fresh l) := by
      rw [← card_neighborFinset_eq_degree, hunion, card_union_of_disjoint hd3,
        card_union_of_disjoint hd1, card_union_of_disjoint hd2, hPar_card,
        hHor_card l hl hl', hFold_card l]
      omega
    have hdg := hdeg l hl hl'
    unfold basePar at hcard; unfold freshCap
    split_ifs at hcard ⊢ <;> omega
  have enum_ex : ∀ l, ∃ R : ℕ → V,
      (∀ j, 10 ≤ l → l < 21 → j < freshCap near hor folds l → R j ∈ Fresh l) ∧
      (∀ w, 10 ≤ l → l < 21 → w ∈ Fresh l → ∃ j < freshCap near hor folds l, R j = w) := by
    intro l
    by_cases hl : 10 ≤ l ∧ l < 21
    · obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq
        ((Fintype.card_coe (Fresh l)).trans (hFresh_card l hl.1 hl.2))
      refine ⟨fun j => if h : j < freshCap near hor folds l then (e.symm ⟨j, h⟩).1 else x, ?_, ?_⟩
      · intro j _ _ hj; simp only [hj, ↓reduceDIte]; exact (e.symm ⟨j, hj⟩).2
      · intro w _ _ hw
        refine ⟨(e ⟨w, hw⟩).1, (e ⟨w, hw⟩).2, ?_⟩
        simp only [(e ⟨w, hw⟩).2, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
    · exact ⟨fun _ => x, fun _ h1 h2 _ => (hl ⟨h1, h2⟩).elim, fun _ h1 h2 _ => (hl ⟨h1, h2⟩).elim⟩
  choose R hRmem hRsurj using enum_ex
  let g : ℕ → V := fun k =>
    if k < 21 then f k
    else if k - 21 < folds.length then (rlist.getD (k - 21) (x, (11, 12))).1
    else
      let s := (freshSlots near hor folds).getD (k - 21 - folds.length) (10, 0)
      R s.1 s.2
  have hg_tree : ∀ i < 21, g i = f i := fun i hi => by simp [g, hi]
  have hg_fold : ∀ {k} (hk : k < rlist.length), g (21 + k) = (rlist[k]).1 := by
    intro k hk
    have h1 : ¬(21 + k < 21) := by omega
    have h2 : k < folds.length := by omega
    simp only [g, h1, ↓reduceIte, Nat.add_sub_cancel_left, h2, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk, Option.getD_some]
  have hg_fresh : ∀ {s : ℕ × ℕ} (hs : s ∈ freshSlots near hor folds),
      g (21 + folds.length + (freshSlots near hor folds).idxOf s) = R s.1 s.2 := by
    intro s hs
    have h1 : ¬(21 + folds.length + (freshSlots near hor folds).idxOf s < 21) := by omega
    have h2 : ¬(21 + folds.length + (freshSlots near hor folds).idxOf s - 21 < folds.length) := by omega
    have hsub : 21 + folds.length + (freshSlots near hor folds).idxOf s - 21 - folds.length =
        (freshSlots near hor folds).idxOf s := by omega
    simp only [g, h1, h2, ↓reduceIte, hsub, List.getD_eq_getElem?_getD, List.getElem?_idxOf hs,
      Option.getD_some]
  refine ⟨g, hg_tree, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- hErange
    intro e he
    simp only [E, List.mem_append] at he
    rcases he with ((ht | hh) | hf) | hfr
    · obtain ⟨h12, h21, -⟩ := mtree_spec e ht
      exact ⟨by omega, by omega⟩
    · obtain ⟨h1, h2, h3⟩ := hhor_valid e hh
      exact ⟨by omega, by omega⟩
    · simp only [foldEdges, List.mem_flatMap, List.mem_zipIdx_iff_getElem?,
        List.mem_cons, List.mem_nil_iff, or_false] at hf
      obtain ⟨⟨⟨u, v⟩, k⟩, hget, rfl | rfl⟩ := hf <;> (
        dsimp only at hget ⊢
        rw [List.getElem?_eq_some_iff] at hget
        obtain ⟨hlt, hv_eq⟩ := hget
        have hm := hr_valid rlist[k] (List.getElem_mem (by omega))
        have heq : (rlist[k]'(by omega)).2 = (u, v) := by simpa [folds] using hv_eq
        rw [heq] at hm; exact ⟨by omega, by omega⟩)
    · simp only [freshEdges, List.mem_map, List.mem_zipIdx_iff_getElem?] at hfr
      obtain ⟨⟨⟨l, j⟩, k⟩, hget, rfl⟩ := hfr
      dsimp only at hget ⊢
      rw [List.getElem?_eq_some_iff] at hget
      obtain ⟨hlt, hv_eq⟩ := hget
      have hmem : (l, j) ∈ freshSlots near hor folds := hv_eq ▸ List.getElem_mem hlt
      obtain ⟨h1, h2, -⟩ := mem_freshSlots_iff.mp hmem
      exact ⟨by omega, by omega⟩
  · -- hE
    intro e he
    simp only [E, List.mem_append] at he
    rcases he with ((ht | hh) | hf) | hfr
    · obtain ⟨-, h21, hp⟩ := mtree_spec e ht
      have h0 : 0 < e.2 := mtree_pos e ht
      have hmp : mpar e.2 < 21 := by have := mpar_lt e.2 h21 h0; omega
      rcases hp with heq | hp
      · rw [heq, hg_tree 6 (by decide), hg_tree 10 (by decide)]; exact hM.adj₂
      · change e.1 = mpar e.2 at hp
        rw [hp, hg_tree _ hmp, hg_tree _ h21]; exact hM.adj e.2 h0 h21
    · obtain ⟨h1, h2, h3⟩ := hhor_valid e hh
      rw [hg_tree e.1 (by omega), hg_tree e.2 h3]
      exact hhor_adj e hh
    · simp only [foldEdges, List.mem_flatMap, List.mem_zipIdx_iff_getElem?,
        List.mem_cons, List.mem_nil_iff, or_false] at hf
      obtain ⟨⟨⟨u, v⟩, k⟩, hget, rfl | rfl⟩ := hf <;> (
        dsimp only at hget ⊢
        rw [List.getElem?_eq_some_iff] at hget
        obtain ⟨hlt, hv_eq⟩ := hget
        have hlt' : k < rlist.length := by omega
        have hm := hr_valid rlist[k] (List.getElem_mem hlt')
        have heq : (rlist[k]).2 = (u, v) := by simpa [folds] using hv_eq
        rw [heq] at hm
        rw [hg_tree _ (by omega), hg_fold hlt'])
      · exact hm.2.2.2.2.1.symm
      · exact hm.2.2.2.2.2.symm
    · simp only [freshEdges, List.mem_map, List.mem_zipIdx_iff_getElem?] at hfr
      obtain ⟨⟨⟨l, j⟩, k⟩, hget, rfl⟩ := hfr
      dsimp only at hget ⊢
      rw [List.getElem?_eq_some_iff] at hget
      obtain ⟨hlt, hv_eq⟩ := hget
      have hmem : (l, j) ∈ freshSlots near hor folds := hv_eq ▸ List.getElem_mem hlt
      obtain ⟨h1, h2, hj⟩ := mem_freshSlots_iff.mp hmem
      have hg_k : g (21 + folds.length + k) = R l j := by
        have h1' : ¬(21 + folds.length + k < 21) := by omega
        have h2' : ¬(21 + folds.length + k - 21 < folds.length) := by omega
        have hsub : 21 + folds.length + k - 21 - folds.length = k := by omega
        simp only [g, h1', h2', ↓reduceIte, hsub, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, hv_eq, Option.getD_some]
      rw [hg_tree l h2, hg_k]
      exact (mem_neighborFinset ..).mp (mem_filter.mp (hRmem l j h1 h2 hj)).1
  · -- hCl
    intro i hi w hw
    have hi21 : i < 21 := List.mem_range.mp hi
    by_cases hi10 : i < 10
    · rw [hg_tree i hi21] at hw
      obtain ⟨j, hj, hmj, rfl⟩ := hM.nbr i hi10 w hw
      refine ⟨j, ?_, (hg_tree j hj).symm⟩
      rcases hmj with h | h
      · left; simp [E, h]
      · right; simp [E, h]
    · have hi10' : 10 ≤ i := by omega
      rw [hg_tree i hi21] at hw
      have hd := dist_adj_le hc x hw
      have hdi : G.dist x (f i) = 3 := hM.dist_three hi10' hi21
      by_cases h2 : G.dist x w = 2
      · by_cases h10 : i = 10
        · subst h10
          rcases hM.two w hw h2 with rfl | rfl
          · exact ⟨4, Or.inr (by simp only [E, List.mem_append]; exact Or.inl (Or.inl (Or.inl (by decide)))),
              (hg_tree 4 (by decide)).symm⟩
          · exact ⟨6, Or.inr (by simp [E, mem_mtree_six_ten]),
              (hg_tree 6 (by decide)).symm⟩
        · have hmp : mpar i < 21 := by have := mpar_lt i hi21 (by omega); omega
          refine ⟨mpar i, Or.inr ?_, (hM.up i (by omega) hi21 w hw h2).trans (hg_tree _ hmp).symm⟩
          simp [E, mem_mtree i hi21 (by omega)]
      by_cases h3 : G.dist x w = 3
      · obtain ⟨j, hj, hj', rfl⟩ := hM.cover₃ hc h3
        have hij : i ≠ j := fun e => G.irrefl (e ▸ hw)
        refine ⟨j, ?_, (hg_tree j hj').symm⟩
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · left; simp only [E, List.mem_append]
          exact Or.inl (Or.inl (Or.inr (hhor_all i j hi10' hlt hj' hw)))
        · right; simp only [E, List.mem_append]
          exact Or.inl (Or.inl (Or.inr (hhor_all j i hj hgt hi21 hw.symm)))
      · have h4 : G.dist x w = 4 := by omega
        by_cases hf : w ∈ Fset
        · have hmemF : w ∈ FoldN i := (hFold_mem hi10' hi21).mpr ⟨hw, h4, hf⟩
          simp only [FoldN, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hmemF
          obtain ⟨t, ⟨ht, ht_inc⟩, rfl⟩ := hmemF
          obtain ⟨k, hk, htk⟩ := List.getElem_of_mem ht
          refine ⟨21 + k, Or.inl ?_, ?_⟩
          · simp only [E, List.mem_append]
            refine Or.inl (Or.inr ?_)
            simp only [foldEdges, List.mem_flatMap, List.mem_zipIdx_iff_getElem?,
              List.mem_cons, List.mem_nil_iff, or_false]
            refine ⟨(t.2, k), ?_, ?_⟩
            · simp [folds, List.getElem?_eq_getElem (by omega : k < rlist.length), htk]
            · rcases ht_inc with h1 | h2
              · simp [h1]
              · simp [h2]
          · rw [hg_fold hk, htk]
        · have hmemFr : w ∈ Fresh i := mem_filter.mpr ⟨(mem_neighborFinset ..).mpr hw, h4, hf⟩
          obtain ⟨j, hj, hRj⟩ := hRsurj i w hi10' hi21 hmemFr
          have hs : (i, j) ∈ freshSlots near hor folds := mem_freshSlots_iff.mpr ⟨hi10', hi21, hj⟩
          let k := (freshSlots near hor folds).idxOf (i, j)
          have hk : k < (freshSlots near hor folds).length := List.idxOf_lt_length_of_mem hs
          refine ⟨21 + folds.length + k, Or.inl ?_, ?_⟩
          · simp only [E, List.mem_append]
            refine Or.inr ?_
            simp only [freshEdges, List.mem_map, List.mem_zipIdx_iff_getElem?]
            exact ⟨((i, j), k), by simp [k, List.getElem?_idxOf hs], rfl⟩
          · rw [hg_fresh hs, hRj]
  · -- hfar
    intro i hi hni
    have hi21 : 21 ≤ i := by
      by_contra hlt
      exact hni (List.mem_range.mpr (by omega))
    rw [hg_tree 0 (by decide), hM.root]
    have h1 : ¬(i < 21) := by omega
    by_cases h2 : i - 21 < folds.length
    · have hk : i - 21 < rlist.length := by omega
      have hgi : g i = (rlist[i - 21]).1 := by
        have := hg_fold hk; simpa [Nat.add_sub_of_le hi21] using this
      rw [hgi]
      exact (hr_valid rlist[i - 21] (List.getElem_mem hk)).1.ge
    · have hk : i - 21 - folds.length < (freshSlots near hor folds).length := by omega
      let s := (freshSlots near hor folds)[i - 21 - folds.length]
      have hs : s ∈ freshSlots near hor folds := List.getElem_mem hk
      obtain ⟨h1', h2', hj⟩ := mem_freshSlots_iff.mp hs
      have hgi : g i = R s.1 s.2 := by
        simp only [g, h1, h2, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hk, Option.getD_some, s]
      rw [hgi]
      exact (mem_filter.mp (hRmem s.1 s.2 h1' h2' hj)).2.1.ge
  · -- hsurj
    intro w hw
    by_cases hf : w ∈ Fset
    · have hmem : w ∈ rlist.map Prod.fst := List.mem_toFinset.mp hf
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hmem
      obtain ⟨k, hk, htk⟩ := List.getElem_of_mem ht
      exact ⟨21 + k, by omega, by omega, by rw [hg_fold hk, htk]⟩
    · obtain ⟨p, hpw, hp⟩ := exists_parent hc x (v := w) (by omega)
      obtain ⟨l₀, hl₀, hl₀', rfl⟩ := hM.cover₃ hc (by omega : G.dist x p = 3)
      have hmemFr : w ∈ Fresh l₀ := mem_filter.mpr ⟨(mem_neighborFinset ..).mpr hpw, hw, hf⟩
      obtain ⟨j, hj, hRj⟩ := hRsurj l₀ w hl₀ hl₀' hmemFr
      have hs : (l₀, j) ∈ freshSlots near hor folds := mem_freshSlots_iff.mpr ⟨hl₀, hl₀', hj⟩
      let k := (freshSlots near hor folds).idxOf (l₀, j)
      have hk : k < (freshSlots near hor folds).length := List.idxOf_lt_length_of_mem hs
      exact ⟨21 + folds.length + k, by omega, by omega, by rw [hg_fresh hs, hRj]⟩
  · -- unique rim child of 10 sits at 21 + folds.length
    intro w hw h10w hcap10
    have hnf : w ∉ Fset := by
      intro hf
      have hmem : w ∈ rlist.map Prod.fst := List.mem_toFinset.mp hf
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hmem
      have h10 := hr_parents t ht 10 (by decide) (by decide) h10w.symm
      obtain ⟨-, hu1, huv, -, -, -⟩ := hr_valid t ht
      omega
    have hmemFr : w ∈ Fresh 10 := mem_filter.mpr ⟨(mem_neighborFinset ..).mpr h10w, hw, hnf⟩
    obtain ⟨j, hj, hRj⟩ := hRsurj 10 w (by decide) (by decide) hmemFr
    have hj0 : j = 0 := by omega
    subst hj0
    have hs : (10, 0) ∈ freshSlots near hor folds :=
      mem_freshSlots_iff.mpr ⟨by decide, by decide, hj⟩
    have hhead : (freshSlots near hor folds).idxOf (10, 0) = 0 := by
      have hm : mparents = 10 :: ((List.range 10).map (· + 11)) := by decide
      rw [freshSlots, hm, List.flatMap_cons, hcap10]
      simp
    have h := hg_fresh hs
    rw [hhead, Nat.add_zero] at h
    exact h.trans hRj

end MathProofs.ErdosGyarfas.DiameterFour.MergedChart
