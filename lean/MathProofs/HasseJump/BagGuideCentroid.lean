import MathProofs.HasseJump.BagSelectLayout

/-! # The centroid of a marked layout

The guide search of the written argument assigns its marks to the leaves of a
witnessing layout and moves from the root into a branch holding more than half
of the marks while one exists. The node where this stops is a centroid: its
side towards the root and each of its children hold at most half of the marks.
With `4t+1` marks a centroid that is a fork is never the root, some branch at
it has at least `t+1` marks, and the edge into that branch has at most `3t`
marks on either side. At a leaf centroid the opposite side has at most `2t`
marks and the leaf holds at least `2t+1` marks to choose from. These are the
two separation shapes of the first and second test of the guide search.

The marks are a set of names. A layout derivation gives a tree with the same
shape whose leaves are its blocks.
-/

namespace HasseJump.Frontier.Detour.Guide
open Finset Detour Select

/-- A rooted binary tree whose leaves carry regions. -/
inductive Tree (n : ℕ) : Type where
  | leaf (C : Area n) : Tree n
  | fork (l r : Tree n) : Tree n

/-- The region of a node is the union of the regions of its leaves. -/
def region : Tree n → Area n
  | .leaf C => C
  | .fork l r => region l ∪ region r

/-- The subtree at a position: the empty path is the root, `false :: p` lies in
the left child of a fork and `true :: p` in the right one. -/
def node : Tree n → List Bool → Option (Tree n)
  | t, [] => some t
  | .leaf _, _ :: _ => none
  | .fork l _, false :: p => node l p
  | .fork _ r, true :: p => node r p

/-- At most half of the marks lie in a region. -/
def Half (W E : Area n) : Prop := (W ∩ E).card * 2 ≤ W.card

/-- At most half of the marks lie outside a region. -/
def Above (W E : Area n) : Prop := (W \ E).card * 2 ≤ W.card

/-- Both children of a node hold at most half of the marks. A leaf qualifies. -/
def Balanced (W : Area n) : Tree n → Prop
  | .leaf _ => True
  | .fork l r => Half W (region l) ∧ Half W (region r)

/-- A centroid of a tree: a position whose subtree has at most half of the marks
above it and at most half of the marks in each of its children. -/
def Centroid (W : Area n) (tr : Tree n) (p : List Bool) : Prop :=
  ∃ sub, node tr p = some sub ∧ Above W (region sub) ∧ Balanced W sub

theorem Above.of_not_half {E : Area n} (h : ¬ Half W E) : Above W E := by
  unfold Half at h
  unfold Above
  have := card_sdiff_add_card_inter W E
  omega

/-- Descending into a child with more than half of the marks ends at a centroid. -/
theorem Tree.centroid (tr : Tree n) (above : Above W (region tr)) : ∃ p, Centroid W tr p := by
  induction tr with
  | leaf C => exact ⟨[], _, rfl, above, trivial⟩
  | fork l r ihl ihr =>
    by_cases hB : Half W (region r)
    · by_cases hA : Half W (region l)
      · exact ⟨[], _, rfl, above, ⟨hA, hB⟩⟩
      · obtain ⟨p, sub, pos, ab, bal⟩ := ihl (Above.of_not_half hA)
        exact ⟨false :: p, sub, pos, ab, bal⟩
    · obtain ⟨p, sub, pos, ab, bal⟩ := ihr (Above.of_not_half hB)
      exact ⟨true :: p, sub, pos, ab, bal⟩

/-- With `4t+1` marks at most `2t` lie in a branch holding at most half. -/
theorem Half.two_thirds {t : ℕ} {E : Area n} (marks : W.card = 4*t+1) (h : Half W E) :
    (W ∩ E).card ≤ 2*t := by
  unfold Half at h; omega

theorem Above.two_thirds {t : ℕ} {E : Area n} (marks : W.card = 4*t+1) (h : Above W E) :
    (W \ E).card ≤ 2*t := by
  unfold Above at h; omega

/-- At a fork centroid with `4t+1` marks some incident branch has at least `t+1`
marks, and the edge into that branch has at most `3t` marks on either side. -/
theorem Centroid.edge {t : ℕ} (marks : W.card = 4*t+1) {tr : Tree n} {p : List Bool}
    {l r : Tree n} (c : Centroid W tr p) (fork : node tr p = some (.fork l r)) :
    ((W \ region l).card ≤ 3*t ∧ (W ∩ region l).card ≤ 2*t ∧ t+1 ≤ (W ∩ region l).card) ∨
    ((W \ region r).card ≤ 3*t ∧ (W ∩ region r).card ≤ 2*t ∧ t+1 ≤ (W ∩ region r).card) ∨
    ((W ∩ region (.fork l r)).card ≤ 3*t ∧
      (W \ region (.fork l r)).card ≤ 2*t ∧ t+1 ≤ (W \ region (.fork l r)).card) := by
  obtain ⟨sub, pos, ab, bal⟩ := c
  rw [fork] at pos
  have only : (.fork l r : Tree n) = sub := Option.some.inj pos
  subst only
  obtain ⟨hA, hB⟩ := bal
  have hWA := card_sdiff_add_card_inter W (region l)
  have hWB := card_sdiff_add_card_inter W (region r)
  have hWE := card_sdiff_add_card_inter W (region (.fork l r))
  have sub : W ∩ region (.fork l r) ⊆ (W ∩ region l) ∪ (W ∩ region r) := by
    intro x hx
    rcases mem_inter.mp hx with ⟨hw, hE⟩
    rcases mem_union.mp hE with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨hw, h⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hw, h⟩)
  have le := (card_le_card sub).trans (card_union_le _ _)
  unfold Half at hA hB
  unfold Above at ab
  omega

/-- With `4t+1` marks inside the tree a fork centroid is never the root. -/
theorem Centroid.fork_not_root {t : ℕ} {tr : Tree n} (cover : W ⊆ region tr) (marks : W.card = 4*t+1)
    {l r : Tree n} (c : Centroid W tr []) (fork : node tr [] = some (.fork l r)) : False := by
  obtain ⟨sub, pos, _, bal⟩ := c
  have tree : tr = (.fork l r : Tree n) :=
    Option.some.inj (show some tr = some (.fork l r) by simpa only [node] using fork)
  subst tree
  rw [fork] at pos
  have only : (.fork l r : Tree n) = sub := Option.some.inj pos
  subst only
  obtain ⟨hA, hB⟩ := bal
  have sub : W ⊆ (W ∩ region l) ∪ (W ∩ region r) := by
    intro x hx
    rcases mem_union.mp (cover hx) with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨hx, h⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hx, h⟩)
  have le := (card_le_card sub).trans (card_union_le _ _)
  unfold Half at hA hB
  omega

/-- At a leaf centroid with `4t+1` marks the opposite side has at most `2t`
marks and the leaf holds at least `2t+1` of them. -/
theorem Centroid.leaf_marks {t : ℕ} (marks : W.card = 4*t+1) {tr : Tree n} {p : List Bool}
    {C : Area n} (c : Centroid W tr p) (leaf : node tr p = some (.leaf C)) :
    (W \ C).card ≤ 2*t ∧ 2*t+1 ≤ (W ∩ C).card := by
  obtain ⟨sub, pos, ab, _⟩ := c
  rw [leaf] at pos
  have only : (.leaf C : Tree n) = sub := Option.some.inj pos
  subst only
  have low : (W \ C).card * 2 ≤ W.card := ab
  have := card_sdiff_add_card_inter W C
  omega

/-- The `2t+1` protected marks of the second test can be chosen in the leaf. -/
theorem Centroid.leaf_choice {t : ℕ} (marks : W.card = 4*t+1) {tr : Tree n} {p : List Bool}
    {C : Area n} (c : Centroid W tr p) (leaf : node tr p = some (.leaf C)) :
    ∃ Y ⊆ W ∩ C, Y.card = 2*t+1 :=
  Finset.exists_subset_card_eq (c.leaf_marks marks leaf).2

/-- Every leaf of the tree is a block of the layout and both children of every
fork are thin. -/
def Realizes (G : Fin n → Fin n → Bool) (b : ℕ) (L : Finset (Area n)) : Tree n → Prop
  | .leaf C => C ∈ L
  | .fork l r => Thin G b (region l) ∧ Thin G b (region r) ∧ Realizes G b L l ∧ Realizes G b L r

/-- A layout derivation gives a tree of the same shape. -/
theorem Layout.tree {D : Area n} (t : Layout G b L D) :
    ∃ tr : Tree n, region tr = D ∧ Realizes G b L tr := by
  induction t with
  | leaf m => exact ⟨.leaf _, rfl, m⟩
  | @fork A B ha hb l r ihl ihr =>
    obtain ⟨tl, el, rl⟩ := ihl
    obtain ⟨tr, er, rr⟩ := ihr
    refine ⟨.fork tl tr, by simp only [region, el, er], ⟨?_, ?_, rl, rr⟩⟩
    · rw [el]; exact ha
    · rw [er]; exact hb

/-- The region of a subtree is contained in the region of the tree. -/
theorem node_region (tr : Tree n) {p : List Bool} {sub : Tree n} (h : node tr p = some sub) :
    region sub ⊆ region tr := by
  induction tr generalizing p with
  | leaf C =>
    cases p with
    | nil => exact Option.some.inj h ▸ Subset.rfl
    | cons q p =>
      cases q <;> simp [node] at h
  | fork l r ihl ihr =>
    cases p with
    | nil => exact Option.some.inj h ▸ Subset.rfl
    | cons q p =>
      cases q with
      | false =>
        simp only [node] at h
        exact (ihl h).trans (by simp only [region]; exact Finset.subset_union_left)
      | true =>
        simp only [node] at h
        exact (ihr h).trans (by simp only [region]; exact Finset.subset_union_right)

end HasseJump.Frontier.Detour.Guide
