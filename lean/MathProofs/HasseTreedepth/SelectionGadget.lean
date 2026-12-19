import MathProofs.HasseTreedepth.ColoringProblems
import Mathlib.Tactic.Linarith

/-!
# Selection gadgets for Number List Coloring

This is the gadget layer of the reduction of Fellows et al. (*Inform. Comput.* 209 (2011),
§2.2) from Multicolored Clique to Number List Coloring, stated for arbitrary index types.

Gadgets `d : D` come in groups `grp d : Γ`. The gadget of `d` is a tree of height two: a root
with `z + 1` children, and the grandchildren `u : U` with `own u = d`, all children of child `0`,
the distinguished child. Every root and child of a gadget of group `g` has the list
`{σ g, σ' g}` of two helper colors of `g`, and a grandchild `u` has the list `{σ' g, chan u}`
with its channel color `chan u`.

With the targets of Fellows et al. for the helper colors, a list coloring meeting all targets
colors exactly one root of each group with `σ g`, the selected gadget, and colors every
grandchild of an unselected gadget with `σ'` (`eq_canon`). So such colorings are the canonical
colorings `canon sel` of the selections `sel : Γ → D`, and the targets of the other colors
become conditions on the channel colors of the selected grandchildren (`numberList_iff`).

Unlike Fellows et al., the count of `σ g` alone forces a single selected gadget per group,
for every `z ≥ 1`; their argument also uses `σ' g` and `z = n^6`.
-/

namespace HasseTreedepth

namespace Selection

open Finset

variable {Γ D U C : Type*}

/-- The vertices of the gadget forest: the root of every gadget `d : D`, the `z + 1` children of
each root (child `0` is the distinguished one), and the grandchildren `u : U`. -/
abbrev Vert (D U : Type*) (z : ℕ) := D ⊕ (D × Fin (z + 1)) ⊕ U

instance instDecidableEqVert {D U : Type*} [DecidableEq D] [DecidableEq U] (z : ℕ) :
    DecidableEq (Vert D U z) :=
  inferInstanceAs (DecidableEq (D ⊕ (D × Fin (z + 1)) ⊕ U))

/-- Parent pointers: a child hangs from its root, and a grandchild `u` from the distinguished
child of its gadget `own u`. -/
def parent (own : U → D) (z : ℕ) : Vert D U z → Option (Vert D U z)
  | .inl _ => none
  | .inr (.inl (d, _)) => some (.inl d)
  | .inr (.inr u) => some (.inr (.inl (own u, 0)))

/-- The gadget forest: every vertex is adjacent to its parent. -/
def graph (own : U → D) (z : ℕ) : SimpleGraph (Vert D U z) :=
  SimpleGraph.fromRel fun v w => parent own z v = some w

/-- The lists: roots and children choose between the helper colors `σ g` and `σ' g` of their
group `g`, a grandchild `u` between `σ' g` and its channel color `chan u`. -/
def lists [DecidableEq C] (grp : D → Γ) (own : U → D) (chan : U → C) (σ σ' : Γ → C) (z : ℕ) :
    Vert D U z → Finset C
  | .inl d => {σ (grp d), σ' (grp d)}
  | .inr (.inl (d, _)) => {σ (grp d), σ' (grp d)}
  | .inr (.inr u) => {σ' (grp (own u)), chan u}

/-- The number of gadgets of the group `g`. -/
def groupCard [Fintype D] [DecidableEq Γ] (grp : D → Γ) (g : Γ) : ℕ :=
  (univ.filter fun d => grp d = g).card

/-- The canonical coloring of a selection `sel`: the root of the selected gadget of each group
gets `σ`, its children `σ'` and its grandchildren their channel colors; every other root gets
`σ'`, its children `σ` and its grandchildren `σ'`. -/
def canon [DecidableEq D] (grp : D → Γ) (own : U → D) (chan : U → C) (σ σ' : Γ → C) (z : ℕ)
    (sel : Γ → D) : Vert D U z → C
  | .inl d => if sel (grp d) = d then σ (grp d) else σ' (grp d)
  | .inr (.inl (d, _)) => if sel (grp d) = d then σ' (grp d) else σ (grp d)
  | .inr (.inr u) => if sel (grp (own u)) = own u then chan u else σ' (grp (own u))

section Graph

variable (own : U → D) {z : ℕ}

theorem adj_child (d : D) (i : Fin (z + 1)) : (graph own z).Adj (.inr (.inl (d, i))) (.inl d) := by
  rw [graph, SimpleGraph.fromRel_adj]
  exact ⟨Sum.inr_ne_inl, Or.inl rfl⟩

theorem adj_grand (u : U) : (graph own z).Adj (.inr (.inr u)) (.inr (.inl (own u, 0))) := by
  rw [graph, SimpleGraph.fromRel_adj]
  exact ⟨by simp, Or.inl rfl⟩

/-- A coloring is proper iff every child differs from its root and every grandchild from the
distinguished child of its gadget. -/
theorem proper_iff (f : Vert D U z → C) :
    (∀ v w, (graph own z).Adj v w → f v ≠ f w) ↔
      (∀ d i, f (.inr (.inl (d, i))) ≠ f (.inl d)) ∧
        ∀ u, f (.inr (.inr u)) ≠ f (.inr (.inl (own u, 0))) := by
  constructor
  · intro h
    exact ⟨fun d i => h _ _ (adj_child own d i), fun u => h _ _ (adj_grand own u)⟩
  · rintro ⟨h1, h2⟩
    have key : ∀ v w, parent own z v = some w → f v ≠ f w := by
      intro v w hvw
      match v, hvw with
      | .inl _, hvw => exact absurd hvw (by simp [parent])
      | .inr (.inl (d, i)), hvw =>
        simp only [parent, Option.some.injEq] at hvw
        subst hvw
        exact h1 d i
      | .inr (.inr u), hvw =>
        simp only [parent, Option.some.injEq] at hvw
        subst hvw
        exact h2 u
    intro v w hvw
    rw [graph, SimpleGraph.fromRel_adj] at hvw
    rcases hvw.2 with h | h
    · exact key v w h
    · exact (key w v h).symm

/-- Depths in the gadget forest: roots `1`, children `2`, grandchildren `3`. -/
def depth : Vert D U z → ℕ
  | .inl _ => 1
  | .inr (.inl _) => 2
  | .inr (.inr _) => 3

/-- **The gadget forest has treedepth at most three**: its parent pointers are an elimination
forest of depth three. -/
def elimForest : ElimForest (Vert D U z) (graph own z).Adj 3 where
  parent := parent own z
  depth := depth
  depth_root v hv := by
    match v, hv with
    | .inl _, _ => rfl
  depth_parent v w hvw := by
    match v, hvw with
    | .inr (.inl (d, _)), hvw =>
      simp only [parent, Option.some.injEq] at hvw
      subst hvw
      rfl
    | .inr (.inr u), hvw =>
      simp only [parent, Option.some.injEq] at hvw
      subst hvw
      rfl
  depth_le v := by
    match v with
    | .inl _ => show 1 ≤ 3; omega
    | .inr (.inl _) => show 2 ≤ 3; omega
    | .inr (.inr _) => show 3 ≤ 3; omega
  comparable v w h := by
    rw [graph, SimpleGraph.fromRel_adj] at h
    rcases h.2 with h | h
    · exact Or.inl (Relation.ReflTransGen.single h)
    · exact Or.inr (Relation.ReflTransGen.single h)

theorem treedepthLE_graph : TreedepthLE (graph own z).Adj 3 := ⟨elimForest own⟩

end Graph

/-- A class of a coloring of the gadget forest splits into roots, children and grandchildren. -/
theorem card_class [Fintype D] [Fintype U] [DecidableEq C] {z : ℕ} (f : Vert D U z → C)
    (κ : C) :
    (univ.filter fun v => f v = κ).card =
      (univ.filter fun d => f (.inl d) = κ).card +
        ((univ.filter fun p : D × Fin (z + 1) => f (.inr (.inl p)) = κ).card +
          (univ.filter fun u => f (.inr (.inr u)) = κ).card) := by
  rw [card_filter_sum, card_filter_sum]

section Valid

variable [DecidableEq C] {grp : D → Γ} {own : U → D} {chan : U → C} {σ σ' : Γ → C} {z : ℕ}
  {f : Vert D U z → C}

theorem root_cases (hl : ∀ v, f v ∈ lists grp own chan σ σ' z v) (d : D) :
    f (.inl d) = σ (grp d) ∨ f (.inl d) = σ' (grp d) := by
  simpa [lists] using hl (.inl d)

theorem child_cases (hl : ∀ v, f v ∈ lists grp own chan σ σ' z v) (d : D) (i : Fin (z + 1)) :
    f (.inr (.inl (d, i))) = σ (grp d) ∨ f (.inr (.inl (d, i))) = σ' (grp d) := by
  simpa [lists] using hl (.inr (.inl (d, i)))

theorem grand_cases (hl : ∀ v, f v ∈ lists grp own chan σ σ' z v) (u : U) :
    f (.inr (.inr u)) = σ' (grp (own u)) ∨ f (.inr (.inr u)) = chan u := by
  simpa [lists] using hl (.inr (.inr u))

variable (hσσ' : ∀ g g', σ g ≠ σ' g') (hl : ∀ v, f v ∈ lists grp own chan σ σ' z v)
  (hp : ∀ v w, (graph own z).Adj v w → f v ≠ f w)
include hσσ' hl hp

omit hσσ' in
/-- A child has `σ` exactly when its root does not. -/
theorem child_eq_sigma_iff (d : D) (i : Fin (z + 1)) :
    f (.inr (.inl (d, i))) = σ (grp d) ↔ f (.inl d) ≠ σ (grp d) := by
  have hne := ((proper_iff own f).1 hp).1 d i
  constructor
  · intro h h'
    exact hne (h.trans h'.symm)
  · intro h
    rcases child_cases hl d i with h' | h'
    · exact h'
    · rcases root_cases hl d with h'' | h''
      · exact absurd h'' h
      · exact absurd (h'.trans h''.symm) hne

/-- A child has `σ'` exactly when its root has `σ`. -/
theorem child_eq_sigma'_iff (d : D) (i : Fin (z + 1)) :
    f (.inr (.inl (d, i))) = σ' (grp d) ↔ f (.inl d) = σ (grp d) := by
  constructor
  · intro h
    by_contra h'
    exact hσσ' _ _ (((child_eq_sigma_iff hl hp d i).2 h').symm.trans h)
  · intro h
    have hne := ((proper_iff own f).1 hp).1 d i
    rcases child_cases hl d i with h' | h'
    · exact absurd (h'.trans h.symm) hne
    · exact h'

/-- The grandchildren of a gadget whose root has `σ` get their channel colors. -/
theorem grand_eq_chan (u : U) (hu : f (.inl (own u)) = σ (grp (own u))) :
    f (.inr (.inr u)) = chan u := by
  have hne := ((proper_iff own f).1 hp).2 u
  have hc := (child_eq_sigma'_iff hσσ' hl hp (own u) 0).2 hu
  rcases grand_cases hl u with h | h
  · exact absurd (h.trans hc.symm) hne
  · exact h

variable (hσ : Function.Injective σ) (hσ' : Function.Injective σ')
  (hchan : ∀ u g, chan u ≠ σ g ∧ chan u ≠ σ' g)
include hσ hσ' hchan

omit hσ' in
/-- **The class of `σ g`:** one vertex for every root of group `g` colored `σ`, and the `z + 1`
children of every other root of group `g`. -/
theorem card_sigma [Fintype D] [Fintype U] [DecidableEq Γ] (g : Γ) :
    (univ.filter fun v => f v = σ g).card =
      (univ.filter fun d => grp d = g ∧ f (.inl d) = σ (grp d)).card +
        (univ.filter fun d => grp d = g ∧ f (.inl d) ≠ σ (grp d)).card * (z + 1) := by
  rw [card_class]
  have hroot : (univ.filter fun d => f (.inl d) = σ g) =
      univ.filter fun d => grp d = g ∧ f (.inl d) = σ (grp d) := by
    ext d
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h
      rcases root_cases hl d with h' | h'
      · exact ⟨hσ (h'.symm.trans h), h'⟩
      · exact absurd (h'.symm.trans h) (hσσ' _ _).symm
    · rintro ⟨rfl, h⟩
      exact h
  have hchild : (univ.filter fun p : D × Fin (z + 1) => f (.inr (.inl p)) = σ g) =
      (univ.filter fun d => grp d = g ∧ f (.inl d) ≠ σ (grp d)) ×ˢ univ := by
    ext ⟨d, i⟩
    simp only [mem_filter, mem_univ, true_and, mem_product, and_true]
    constructor
    · intro h
      rcases child_cases hl d i with h' | h'
      · have hg : grp d = g := hσ (h'.symm.trans h)
        refine ⟨hg, (child_eq_sigma_iff hl hp d i).1 h'⟩
      · exact absurd (h'.symm.trans h) (hσσ' _ _).symm
    · rintro ⟨rfl, h⟩
      exact (child_eq_sigma_iff hl hp d i).2 h
  have hgrand : (univ.filter fun u => f (.inr (.inr u)) = σ g) = ∅ := by
    refine filter_eq_empty_iff.2 fun u _ h => ?_
    rcases grand_cases hl u with h' | h'
    · exact hσσ' _ _ (h.symm.trans h')
    · exact (hchan u g).1 (h'.symm.trans h)
  rw [hroot, hchild, hgrand, card_product, card_univ, Fintype.card_fin, card_empty, add_zero]

omit hσ in
/-- **The class of `σ' g`:** the other roots of group `g`, the `z + 1` children of every root of
group `g` colored `σ`, and the grandchildren colored `σ' g`, which lie in gadgets whose roots
have `σ'`. -/
theorem card_sigma' [Fintype D] [Fintype U] [DecidableEq Γ] (g : Γ) :
    (univ.filter fun v => f v = σ' g).card =
      (univ.filter fun d => grp d = g ∧ f (.inl d) ≠ σ (grp d)).card +
        ((univ.filter fun d => grp d = g ∧ f (.inl d) = σ (grp d)).card * (z + 1) +
          (univ.filter fun u => (grp (own u) = g ∧ f (.inl (own u)) ≠ σ (grp (own u))) ∧
            f (.inr (.inr u)) = σ' g).card) := by
  rw [card_class]
  have hroot : (univ.filter fun d => f (.inl d) = σ' g) =
      univ.filter fun d => grp d = g ∧ f (.inl d) ≠ σ (grp d) := by
    ext d
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h
      rcases root_cases hl d with h' | h'
      · exact absurd (h'.symm.trans h) (hσσ' _ _)
      · exact ⟨hσ' (h'.symm.trans h), fun h'' => hσσ' _ _ (h''.symm.trans h')⟩
    · rintro ⟨rfl, h⟩
      exact (root_cases hl d).resolve_left h
  have hchild : (univ.filter fun p : D × Fin (z + 1) => f (.inr (.inl p)) = σ' g) =
      (univ.filter fun d => grp d = g ∧ f (.inl d) = σ (grp d)) ×ˢ univ := by
    ext ⟨d, i⟩
    simp only [mem_filter, mem_univ, true_and, mem_product, and_true]
    constructor
    · intro h
      rcases child_cases hl d i with h' | h'
      · exact absurd (h'.symm.trans h) (hσσ' _ _)
      · exact ⟨hσ' (h'.symm.trans h), (child_eq_sigma'_iff hσσ' hl hp d i).1 h'⟩
    · rintro ⟨rfl, h⟩
      exact (child_eq_sigma'_iff hσσ' hl hp d i).2 h
  have hgrand : (univ.filter fun u => f (.inr (.inr u)) = σ' g) =
      univ.filter fun u => (grp (own u) = g ∧ f (.inl (own u)) ≠ σ (grp (own u))) ∧
        f (.inr (.inr u)) = σ' g := by
    ext u
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h
      refine ⟨⟨?_, fun h' => ?_⟩, h⟩
      · rcases grand_cases hl u with h' | h'
        · exact hσ' (h'.symm.trans h)
        · exact absurd (h'.symm.trans h) (hchan u g).2
      · rw [grand_eq_chan hσσ' hl hp u h'] at h
        exact (hchan u g).2 h
    · exact And.right
  rw [hroot, hchild, hgrand, card_product, card_univ, Fintype.card_fin]

end Valid

section Count

variable [Fintype D] [Fintype U] [DecidableEq Γ] [DecidableEq D] [DecidableEq C]
  {grp : D → Γ} {own : U → D} {chan : U → C} {σ σ' : Γ → C} {z : ℕ} {N : Γ → ℕ}

omit [Fintype D] [DecidableEq Γ] in
/-- The grandchildren of the gadgets of a set `T` of gadgets of group `g`, `N g` per gadget. -/
theorem card_grand_of (hN : ∀ d, (univ.filter fun u => own u = d).card = N (grp d)) (g : Γ)
    (T : Finset D) (hT : ∀ d ∈ T, grp d = g) :
    (univ.filter fun u => own u ∈ T).card = T.card * N g := by
  have hfib : ∀ d ∈ T,
      ((univ.filter fun u => own u ∈ T).filter fun u => own u = d).card = N g := by
    intro d hd
    rw [filter_filter, ← hT d hd, ← hN d]
    congr 1
    ext u
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨h ▸ hd, h⟩⟩
  rw [card_eq_sum_card_fiberwise (s := univ.filter fun u => own u ∈ T) (t := T) (f := own)
    (fun u hu => (mem_filter.1 hu).2), sum_congr rfl hfib, sum_const, smul_eq_mul]

variable (hσσ' : ∀ g g', σ g ≠ σ' g') (hσ : Function.Injective σ)
  (hσ' : Function.Injective σ') (hchan : ∀ u g, chan u ≠ σ g ∧ chan u ≠ σ' g)
  (hN : ∀ d, (univ.filter fun u => own u = d).card = N (grp d))
include hσσ' hσ hσ' hchan hN

/-- **The targets force the canonical coloring.** A list coloring of the gadget forest that
meets the targets of Fellows et al. for the helper colors selects one gadget in each group and
is the canonical coloring of that selection. -/
theorem eq_canon (hz : D → 0 < z) {f : Vert D U z → C}
    (hl : ∀ v, f v ∈ lists grp own chan σ σ' z v) (hp : ∀ v w, (graph own z).Adj v w → f v ≠ f w)
    (h1 : ∀ g, (univ.filter fun v => f v = σ g).card = (groupCard grp g - 1) * (z + 1) + 1)
    (h2 : ∀ g, (univ.filter fun v => f v = σ' g).card =
      (groupCard grp g - 1) + (z + 1) + (groupCard grp g - 1) * N g) :
    ∃ sel : Γ → D, (∀ g, grp (sel g) = g) ∧ f = canon grp own chan σ σ' z sel := by
  -- In each group exactly one root has `σ`.
  have hsplit : ∀ g, (univ.filter fun d => grp d = g ∧ f (.inl d) = σ (grp d)).card +
      (univ.filter fun d => grp d = g ∧ f (.inl d) ≠ σ (grp d)).card = groupCard grp g := by
    intro g
    have := card_filter_add_card_filter_not (s := univ.filter fun d => grp d = g)
      (fun d => f (.inl d) = σ (grp d))
    rw [filter_filter, filter_filter] at this
    simpa only [groupCard, ne_eq] using this
  have hone : ∀ g, (univ.filter fun d => grp d = g ∧ f (.inl d) = σ (grp d)).card = 1 := by
    intro g
    have hs := hsplit g
    have hc := (card_sigma hσσ' hl hp hσ hchan g).symm.trans (h1 g)
    have hzpos : 0 < groupCard grp g → 0 < z := fun h => by
      obtain ⟨d, -⟩ := card_pos.1 h
      exact hz d
    generalize (univ.filter fun d => grp d = g ∧ f (.inl d) = σ (grp d)).card = s at hs hc ⊢
    generalize (univ.filter fun d => grp d = g ∧ f (.inl d) ≠ σ (grp d)).card = t at hs hc
    rw [← hs] at hc hzpos
    rcases Nat.lt_trichotomy s 1 with hlt | heq | hgt
    · obtain rfl : s = 0 := by omega
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp at hc
      · have hz' := hzpos (by omega)
        obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        simp only [zero_add, add_tsub_cancel_right] at hc
        nlinarith
    · exact heq
    · have hz' := hzpos (by omega)
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 2 := ⟨s - 2, by omega⟩
      have : s' + 2 + t - 1 = s' + 1 + t := by omega
      rw [this] at hc
      nlinarith
  -- The selection.
  have hsel : ∀ g, ∃ d, (grp d = g ∧ f (.inl d) = σ (grp d)) ∧
      ∀ d', grp d' = g ∧ f (.inl d') = σ (grp d') → d' = d := by
    intro g
    obtain ⟨d, hd⟩ := card_eq_one.1 (hone g)
    have hmem : ∀ d', d' ∈ (univ.filter fun d => grp d = g ∧ f (.inl d) = σ (grp d)) ↔
        d' = d := by
      intro d'
      rw [hd, mem_singleton]
    exact ⟨d, (mem_filter.1 ((hmem d).2 rfl)).2,
      fun d' hd' => (hmem d').1 (mem_filter.2 ⟨mem_univ _, hd'⟩)⟩
  choose sel hsel_spec hsel_uniq using hsel
  have hgrp : ∀ g, grp (sel g) = g := fun g => (hsel_spec g).1
  have hroot : ∀ d, f (.inl d) = σ (grp d) ↔ sel (grp d) = d := by
    intro d
    constructor
    · intro h
      exact (hsel_uniq (grp d) d ⟨rfl, h⟩).symm
    · intro h
      have := (hsel_spec (grp d)).2
      rw [h] at this
      exact this
  -- Every grandchild of an unselected gadget has `σ'`.
  have hgrand : ∀ u, f (.inl (own u)) ≠ σ (grp (own u)) → f (.inr (.inr u)) = σ' (grp (own u)) := by
    intro u hu
    have hcount := (card_sigma' hσσ' hl hp hσ' hchan (grp (own u))).symm.trans (h2 (grp (own u)))
    have hs := hsplit (grp (own u))
    rw [hone] at hs hcount
    have hall := card_grand_of hN (grp (own u))
      (univ.filter fun d => grp d = grp (own u) ∧ f (.inl d) ≠ σ (grp d))
      (fun d hd => (mem_filter.1 hd).2.1)
    set g := grp (own u) with hg
    set T := univ.filter fun d => grp d = g ∧ f (.inl d) ≠ σ (grp d) with hTdef
    have hT : T.card = groupCard grp g - 1 := by omega
    rw [hT] at hall
    have hsub : (univ.filter fun u => (grp (own u) = g ∧ f (.inl (own u)) ≠ σ (grp (own u))) ∧
        f (.inr (.inr u)) = σ' g) ⊆ univ.filter fun u => own u ∈ T := by
      intro u' hu'
      simp only [mem_filter, mem_univ, true_and, T] at hu' ⊢
      exact hu'.1
    have heq := eq_of_subset_of_card_le hsub (by omega)
    have hmem : u ∈ univ.filter fun u => own u ∈ T := by
      simp only [mem_filter, mem_univ, true_and, T]
      exact ⟨rfl, hu⟩
    rw [← heq] at hmem
    exact (mem_filter.1 hmem).2.2
  refine ⟨sel, hgrp, funext fun v => ?_⟩
  match v with
  | .inl d =>
    simp only [canon]
    split_ifs with h
    · exact (hroot d).2 h
    · exact (root_cases hl d).resolve_left fun h' => h ((hroot d).1 h')
  | .inr (.inl (d, i)) =>
    simp only [canon]
    split_ifs with h
    · exact (child_eq_sigma'_iff hσσ' hl hp d i).2 ((hroot d).2 h)
    · exact (child_eq_sigma_iff hl hp d i).2 fun h' => h ((hroot d).1 h')
  | .inr (.inr u) =>
    simp only [canon]
    split_ifs with h
    · exact grand_eq_chan hσσ' hl hp u ((hroot (own u)).2 h)
    · exact hgrand u fun h' => h ((hroot (own u)).1 h')

end Count

section Canon

variable [DecidableEq D] [DecidableEq C] {grp : D → Γ} {own : U → D} {chan : U → C}
  {σ σ' : Γ → C} {z : ℕ}

theorem canon_mem_lists (sel : Γ → D) (v : Vert D U z) :
    canon grp own chan σ σ' z sel v ∈ lists grp own chan σ σ' z v := by
  match v with
  | .inl d =>
    simp only [canon, lists]
    split_ifs <;> simp
  | .inr (.inl (d, i)) =>
    simp only [canon, lists]
    split_ifs <;> simp
  | .inr (.inr u) =>
    simp only [canon, lists]
    split_ifs <;> simp

omit [DecidableEq C] in
theorem canon_proper (hσσ' : ∀ g g', σ g ≠ σ' g') (hchan : ∀ u g, chan u ≠ σ g ∧ chan u ≠ σ' g)
    (sel : Γ → D) (v w : Vert D U z) (hvw : (graph own z).Adj v w) :
    canon grp own chan σ σ' z sel v ≠ canon grp own chan σ σ' z sel w := by
  revert v w
  rw [proper_iff]
  refine ⟨fun d i => ?_, fun u => ?_⟩
  · simp only [canon]
    split_ifs
    · exact (hσσ' _ _).symm
    · exact hσσ' _ _
  · simp only [canon]
    split_ifs
    · exact (hchan u _).2
    · exact (hσσ' _ _).symm

omit [DecidableEq C] in
theorem canon_root_iff (hσσ' : ∀ g g', σ g ≠ σ' g') (sel : Γ → D) (d : D) :
    canon grp own chan σ σ' z sel (.inl d) = σ (grp d) ↔ sel (grp d) = d := by
  simp only [canon]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h' => absurd h'.symm (hσσ' _ _), fun h' => absurd h' h⟩

variable [Fintype D] [Fintype U] [DecidableEq Γ]

/-- The group of `g` without its selected gadget. -/
theorem card_unselected {sel : Γ → D} (hsel : ∀ g, grp (sel g) = g) (g : Γ) :
    (univ.filter fun d => grp d = g ∧ sel (grp d) ≠ d).card = groupCard grp g - 1 := by
  have h1 : (univ.filter fun d => grp d = g ∧ sel (grp d) = d) = {sel g} := by
    ext d
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨rfl, h⟩
      exact h.symm
    · rintro rfl
      exact ⟨hsel _, by rw [hsel]⟩
  have := card_filter_add_card_filter_not (s := univ.filter fun d => grp d = g)
    (fun d => sel (grp d) = d)
  rw [filter_filter, filter_filter, h1, card_singleton] at this
  simp only [groupCard, ne_eq]
  omega

theorem canon_card_sigma (hσσ' : ∀ g g', σ g ≠ σ' g') (hσ : Function.Injective σ)
    (hchan : ∀ u g, chan u ≠ σ g ∧ chan u ≠ σ' g) {sel : Γ → D} (hsel : ∀ g, grp (sel g) = g)
    (g : Γ) :
    (univ.filter fun v => canon grp own chan σ σ' z sel v = σ g).card =
      (groupCard grp g - 1) * (z + 1) + 1 := by
  rw [card_sigma hσσ' (canon_mem_lists sel) (canon_proper hσσ' hchan sel) hσ hchan g]
  have h1 : (univ.filter fun d => grp d = g ∧
      canon grp own chan σ σ' z sel (.inl d) = σ (grp d)).card = 1 := by
    rw [card_eq_one]
    refine ⟨sel g, ?_⟩
    ext d
    simp only [mem_filter, mem_univ, true_and, mem_singleton, canon_root_iff hσσ']
    constructor
    · rintro ⟨rfl, h⟩
      exact h.symm
    · rintro rfl
      exact ⟨hsel _, by rw [hsel]⟩
  have h2 : (univ.filter fun d => grp d = g ∧
      canon grp own chan σ σ' z sel (.inl d) ≠ σ (grp d)).card = groupCard grp g - 1 := by
    simp only [ne_eq, canon_root_iff hσσ']
    exact card_unselected hsel g
  rw [h1, h2]
  omega

theorem canon_card_sigma' {N : Γ → ℕ} (hσσ' : ∀ g g', σ g ≠ σ' g')
    (hσ' : Function.Injective σ') (hchan : ∀ u g, chan u ≠ σ g ∧ chan u ≠ σ' g)
    (hN : ∀ d, (univ.filter fun u => own u = d).card = N (grp d)) {sel : Γ → D}
    (hsel : ∀ g, grp (sel g) = g) (g : Γ) :
    (univ.filter fun v => canon grp own chan σ σ' z sel v = σ' g).card =
      (groupCard grp g - 1) + (z + 1) + (groupCard grp g - 1) * N g := by
  rw [card_sigma' hσσ' (canon_mem_lists sel) (canon_proper hσσ' hchan sel) hσ' hchan g]
  have h1 : (univ.filter fun d => grp d = g ∧
      canon grp own chan σ σ' z sel (.inl d) = σ (grp d)).card = 1 := by
    rw [card_eq_one]
    refine ⟨sel g, ?_⟩
    ext d
    simp only [mem_filter, mem_univ, true_and, mem_singleton, canon_root_iff hσσ']
    constructor
    · rintro ⟨rfl, h⟩
      exact h.symm
    · rintro rfl
      exact ⟨hsel _, by rw [hsel]⟩
  have h2 : (univ.filter fun d => grp d = g ∧
      canon grp own chan σ σ' z sel (.inl d) ≠ σ (grp d)).card = groupCard grp g - 1 := by
    simp only [ne_eq, canon_root_iff hσσ']
    exact card_unselected hsel g
  have h3 : (univ.filter fun u => (grp (own u) = g ∧
      canon grp own chan σ σ' z sel (.inl (own u)) ≠ σ (grp (own u))) ∧
        canon grp own chan σ σ' z sel (.inr (.inr u)) = σ' g) =
      univ.filter fun u => own u ∈ univ.filter fun d => grp d = g ∧ sel (grp d) ≠ d := by
    ext u
    simp only [mem_filter, mem_univ, true_and, ne_eq, canon_root_iff hσσ']
    constructor
    · exact And.left
    · rintro ⟨rfl, h⟩
      refine ⟨⟨rfl, h⟩, ?_⟩
      simp only [canon, h, ↓reduceIte]
  rw [h1, h2, h3, card_grand_of hN g _ fun d hd => (mem_filter.1 hd).2.1, card_unselected hsel g]
  omega

omit [DecidableEq Γ] in
theorem canon_card_other (sel : Γ → D) (κ : C)
    (hκ : ∀ g, κ ≠ σ g ∧ κ ≠ σ' g) :
    (univ.filter fun v => canon grp own chan σ σ' z sel v = κ).card =
      (univ.filter fun u => sel (grp (own u)) = own u ∧ chan u = κ).card := by
  rw [card_class]
  have hroot : (univ.filter fun d => canon grp own chan σ σ' z sel (.inl d) = κ) = ∅ := by
    refine filter_eq_empty_iff.2 fun d _ h => ?_
    have hm := canon_mem_lists (grp := grp) (own := own) (chan := chan) (σ := σ) (σ' := σ')
      (z := z) sel (.inl d)
    rw [h] at hm
    simp only [lists, mem_insert, mem_singleton] at hm
    rcases hm with hm | hm
    · exact (hκ _).1 hm
    · exact (hκ _).2 hm
  have hchild : (univ.filter fun p : D × Fin (z + 1) =>
      canon grp own chan σ σ' z sel (.inr (.inl p)) = κ) = ∅ := by
    refine filter_eq_empty_iff.2 fun p _ h => ?_
    have hm := canon_mem_lists (grp := grp) (own := own) (chan := chan) (σ := σ) (σ' := σ')
      (z := z) sel (.inr (.inl p))
    rw [h] at hm
    simp only [lists, mem_insert, mem_singleton] at hm
    rcases hm with hm | hm
    · exact (hκ _).1 hm
    · exact (hκ _).2 hm
  have hgrand : (univ.filter fun u => canon grp own chan σ σ' z sel (.inr (.inr u)) = κ) =
      univ.filter fun u => sel (grp (own u)) = own u ∧ chan u = κ := by
    ext u
    rw [mem_filter, mem_filter]
    simp only [mem_univ, true_and]
    by_cases h : sel (grp (own u)) = own u
    · simp only [canon, h, ↓reduceIte, true_and]
    · simp only [canon, h, ↓reduceIte, false_and, iff_false]
      exact fun h' => (hκ _).2 h'.symm
  rw [hroot, hchild, hgrand, card_empty, card_empty, zero_add, zero_add]

end Canon

/-- **Selection gadgets.** With the targets of Fellows et al. for the helper colors, the
gadget forest has a number list coloring iff some selection of one gadget per group meets the
targets of all other colors with the channel colors of the selected grandchildren. -/
theorem numberList_iff [Fintype D] [Fintype U] [DecidableEq Γ] [DecidableEq D] [DecidableEq C]
    {grp : D → Γ} {own : U → D} {chan : U → C} {σ σ' : Γ → C} {z : ℕ} {N : Γ → ℕ}
    (hz : D → 0 < z) (hσσ' : ∀ g g', σ g ≠ σ' g') (hσ : Function.Injective σ)
    (hσ' : Function.Injective σ') (hchan : ∀ u g, chan u ≠ σ g ∧ chan u ≠ σ' g)
    (hN : ∀ d, (univ.filter fun u => own u = d).card = N (grp d)) (h : C → ℕ)
    (hhσ : ∀ g, h (σ g) = (groupCard grp g - 1) * (z + 1) + 1)
    (hhσ' : ∀ g, h (σ' g) = (groupCard grp g - 1) + (z + 1) + (groupCard grp g - 1) * N g) :
    NumberListColorable (graph own z) (lists grp own chan σ σ' z) h ↔
      ∃ sel : Γ → D, (∀ g, grp (sel g) = g) ∧
        ∀ κ, (∀ g, κ ≠ σ g ∧ κ ≠ σ' g) →
          (univ.filter fun u => sel (grp (own u)) = own u ∧ chan u = κ).card = h κ := by
  constructor
  · rintro ⟨f, hl, hp, hc⟩
    obtain ⟨sel, hsel, rfl⟩ := eq_canon hσσ' hσ hσ' hchan hN hz hl hp
      (fun g => (hc _).trans (hhσ g)) (fun g => (hc _).trans (hhσ' g))
    exact ⟨sel, hsel, fun κ hκ => (canon_card_other sel κ hκ).symm.trans (hc κ)⟩
  · rintro ⟨sel, hsel, hκ⟩
    refine ⟨canon grp own chan σ σ' z sel, canon_mem_lists sel, canon_proper hσσ' hchan sel,
      fun c => ?_⟩
    by_cases h1 : ∃ g, c = σ g
    · obtain ⟨g, rfl⟩ := h1
      rw [canon_card_sigma hσσ' hσ hchan hsel g, hhσ]
    by_cases h2 : ∃ g, c = σ' g
    · obtain ⟨g, rfl⟩ := h2
      rw [canon_card_sigma' hσσ' hσ' hchan hN hsel g, hhσ']
    have hc : ∀ g, c ≠ σ g ∧ c ≠ σ' g := fun g =>
      ⟨fun h' => h1 ⟨g, h'⟩, fun h' => h2 ⟨g, h'⟩⟩
    rw [canon_card_other sel c hc, hκ c hc]

end Selection

end HasseTreedepth
