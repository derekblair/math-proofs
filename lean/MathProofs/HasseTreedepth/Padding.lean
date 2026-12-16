import MathProofs.HasseTreedepth.Colorings
import MathProofs.HasseTreedepth.Treedepth
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Equitable coloring and padding

An equitable `r`-coloring of a graph `G` is a proper coloring by `Fin r` in which any two color
classes differ in size by at most one (`Equitable`). Adding a clique on `q = padCount n r` new
vertices, where `n = |V|`, makes `r` divide the number of vertices, and for `r > 0` the graph `G`
has an equitable `r`-coloring iff the padded graph has a balanced proper `r`-coloring, all of
whose classes have `s = padClass n r` vertices (`exists_equitable_iff`).

The padded graph is given by edge ends: its edges are its ordered adjacent pairs (`PadEdge`), so
each edge appears in both orientations. Padding raises treedepth to at most `max d q`
(`treedepthLE_pad`), and `q < r`.
-/

universe u

namespace HasseTreedepth

open Finset

/-! ### Equitable colorings -/

/-- An equitable `r`-coloring of `G`: a proper coloring by `Fin r` in which any two color classes
differ in size by at most one. -/
def Equitable {V : Type u} [Fintype V] {r : ℕ} (G : SimpleGraph V) (c : V → Fin r) : Prop :=
  (∀ v w, G.Adj v w → c v ≠ c w) ∧
    ∀ i j, (univ.filter fun v => c v = i).card ≤ (univ.filter fun v => c v = j).card + 1

/-! ### Padding arithmetic -/

/-- The number of padding vertices: the least `q` with `r ∣ n + q` (for `r > 0`). -/
def padCount (n r : ℕ) : ℕ := (r - n % r) % r

/-- The size of every color class after padding. -/
def padClass (n r : ℕ) : ℕ := (n + padCount n r) / r

theorem padCount_lt (n : ℕ) {r : ℕ} (hr : 0 < r) : padCount n r < r := Nat.mod_lt _ hr

/-- At most `r` padding vertices, also for `r = 0`. -/
theorem padCount_le (n r : ℕ) : padCount n r ≤ r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [padCount]
  · exact (padCount_lt n hr).le

theorem mul_padClass (n : ℕ) {r : ℕ} (hr : 0 < r) : r * padClass n r = n + padCount n r := by
  have h1 := Nat.div_add_mod n r
  have h2 := Nat.mod_lt n hr
  unfold padClass padCount
  rcases Nat.eq_zero_or_pos (n % r) with h | h
  · rw [h, Nat.sub_zero, Nat.mod_self, Nat.add_zero]
    rw [h, Nat.add_zero] at h1
    exact h1
  · rw [Nat.mod_eq_of_lt (by omega : r - n % r < r)]
    have h3 : n + (r - n % r) = r * (n / r + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [h3, Nat.mul_div_cancel_left _ hr]

theorem padClass_le (n r : ℕ) : padClass n r ≤ n + padCount n r := Nat.div_le_self _ _

/-! ### The padded graph -/

section Pad

variable {V : Type u} (G : SimpleGraph V) (q : ℕ)

/-- Adjacency of `G` together with a clique on `q` new vertices. -/
def padAdj : V ⊕ Fin q → V ⊕ Fin q → Prop
  | .inl v, .inl w => G.Adj v w
  | .inr i, .inr j => i ≠ j
  | .inl _, .inr _ => False
  | .inr _, .inl _ => False

instance [DecidableRel G.Adj] : DecidableRel (padAdj G q)
  | .inl v, .inl w => inferInstanceAs (Decidable (G.Adj v w))
  | .inr i, .inr j => inferInstanceAs (Decidable (i ≠ j))
  | .inl _, .inr _ => isFalse fun h => h
  | .inr _, .inl _ => isFalse fun h => h

/-- The edges of the padded graph: its ordered adjacent pairs. -/
abbrev PadEdge : Type u := {x : (V ⊕ Fin q) × (V ⊕ Fin q) // padAdj G q x.1 x.2}

/-- The first end of an edge of the padded graph. -/
def padLeft (e : PadEdge G q) : V ⊕ Fin q := e.1.1

/-- The second end of an edge of the padded graph. -/
def padRight (e : PadEdge G q) : V ⊕ Fin q := e.1.2

variable {G q}

/-- The edges of the padded graph are those of `G` and of the clique. -/
theorem proper_pad_iff [Fintype V] {r : ℕ} (k : V ⊕ Fin q → Fin r) :
    Proper (padLeft G q) (padRight G q) k ↔
      (∀ v w, G.Adj v w → k (.inl v) ≠ k (.inl w)) ∧
        ∀ i j : Fin q, i ≠ j → k (.inr i) ≠ k (.inr j) := by
  constructor
  · intro h
    exact ⟨fun v w hvw => h ⟨(.inl v, .inl w), hvw⟩, fun i j hij => h ⟨(.inr i, .inr j), hij⟩⟩
  · rintro ⟨h1, h2⟩ ⟨⟨x, y⟩, hxy⟩
    match x, y, hxy with
    | .inl v, .inl w, hxy => exact h1 v w hxy
    | .inr i, .inr j, hxy => exact h2 i j hxy
    | .inl _, .inr _, hxy => exact False.elim hxy
    | .inr _, .inl _, hxy => exact False.elim hxy

/-- The ends of an edge of the padded graph are adjacent. -/
theorem padAdj_of_edgeAdj {x y : V ⊕ Fin q} (h : EdgeAdj (padLeft G q) (padRight G q) x y) :
    padAdj G q x y ∨ padAdj G q y x := by
  obtain ⟨⟨⟨a, b⟩, hab⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact Or.inl hab
  · exact Or.inr hab

theorem card_padEdge_le [Fintype V] [DecidableRel G.Adj] :
    Fintype.card (PadEdge G q) ≤ (Fintype.card V + q) ^ 2 := by
  refine (Fintype.card_subtype_le _).trans_eq ?_
  rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Nat.pow_two]

end Pad

/-! ### Sizes of the padded graph for `r` colors -/

section Sizes

variable {V : Type u} [Fintype V] {r : ℕ}

theorem card_padVertices (hr : 0 < r) :
    Fintype.card (V ⊕ Fin (padCount (Fintype.card V) r)) = r * padClass (Fintype.card V) r := by
  rw [Fintype.card_sum, Fintype.card_fin, mul_padClass _ hr]

theorem card_padVertices_le :
    Fintype.card (V ⊕ Fin (padCount (Fintype.card V) r)) ≤ Fintype.card V + r := by
  have := padCount_le (Fintype.card V) r
  rw [Fintype.card_sum, Fintype.card_fin]
  omega

theorem card_padEdge_le_sq (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card (PadEdge G (padCount (Fintype.card V) r)) ≤
      (Fintype.card V + r) * (Fintype.card V + r) := by
  have := padCount_le (Fintype.card V) r
  refine card_padEdge_le.trans ?_
  rw [Nat.pow_two]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem padClass_le_card_add :
    padClass (Fintype.card V) r ≤ Fintype.card V + r := by
  have := padCount_le (Fintype.card V) r
  have := padClass_le (Fintype.card V) r
  omega

end Sizes

/-! ### Equitable colorings and balanced colorings of the padded graph -/

section Equiv

variable {V : Type u} [Fintype V] {r : ℕ}

theorem card_filter_sum {α β : Type*} [Fintype α] [Fintype β] (P : α ⊕ β → Prop)
    [DecidablePred P] :
    (univ.filter P).card =
      (univ.filter fun a => P (.inl a)).card + (univ.filter fun b => P (.inr b)).card := by
  simp only [card_filter, Fintype.sum_sum_type]

theorem card_class_elim {q : ℕ} (c : V → Fin r) (g : Fin q → Fin r) (j : Fin r) :
    (univ.filter fun x => Sum.elim c g x = j).card =
      (univ.filter fun v => c v = j).card + (univ.filter fun i => g i = j).card :=
  card_filter_sum _

theorem sum_card_classes (c : V → Fin r) :
    ∑ j, (univ.filter fun v => c v = j).card = Fintype.card V := by
  rw [← card_univ,
    card_eq_sum_card_fiberwise (f := c) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]

theorem sum_const_fin (s : ℕ) : ∑ _j : Fin r, s = r * s := by
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- In an equitable coloring every class has `s - 1` or `s` vertices, where `s = padClass n r`. -/
theorem class_bounds (hr : 0 < r) {c : V → Fin r}
    (hc : ∀ i j, (univ.filter fun v => c v = i).card ≤ (univ.filter fun v => c v = j).card + 1)
    (j : Fin r) :
    (univ.filter fun v => c v = j).card ≤ padClass (Fintype.card V) r ∧
      padClass (Fintype.card V) r ≤ (univ.filter fun v => c v = j).card + 1 := by
  have hs := mul_padClass (Fintype.card V) hr
  have hq := padCount_lt (Fintype.card V) hr
  have hsum := sum_card_classes c
  constructor
  · by_contra hlt
    have hle : ∀ i ∈ (univ : Finset (Fin r)),
        padClass (Fintype.card V) r ≤ (univ.filter fun v => c v = i).card := fun i _ => by
      have := hc j i
      omega
    have := sum_lt_sum hle ⟨j, mem_univ _, by omega⟩
    rw [sum_const_fin, hsum] at this
    omega
  · by_contra hlt
    have hle : ∀ i ∈ (univ : Finset (Fin r)),
        (univ.filter fun v => c v = i).card ≤ padClass (Fintype.card V) r - 1 := fun i _ => by
      have := hc i j
      omega
    have := sum_le_sum hle
    rw [sum_const_fin, hsum, Nat.mul_sub_one] at this
    have := Nat.le_mul_of_pos_right r (by omega : 0 < padClass (Fintype.card V) r)
    omega

/-- In an equitable coloring exactly `q` classes have `s - 1` vertices. -/
theorem card_deficient (hr : 0 < r) {c : V → Fin r}
    (hc : ∀ i j, (univ.filter fun v => c v = i).card ≤ (univ.filter fun v => c v = j).card + 1) :
    (univ.filter fun j : Fin r =>
        (univ.filter fun v => c v = j).card ≠ padClass (Fintype.card V) r).card =
      padCount (Fintype.card V) r := by
  have hs := mul_padClass (Fintype.card V) hr
  have key : ∑ j : Fin r, ((univ.filter fun v => c v = j).card +
      if (univ.filter fun v => c v = j).card ≠ padClass (Fintype.card V) r then 1 else 0) =
      ∑ _j : Fin r, padClass (Fintype.card V) r := by
    refine sum_congr rfl fun j _ => ?_
    have := class_bounds hr hc j
    split_ifs <;> omega
  rw [sum_add_distrib, sum_card_classes, ← card_filter, sum_const_fin] at key
  omega

/-- **Padding.** For `r > 0`, `G` has an equitable `r`-coloring iff the padded graph has a
balanced proper `r`-coloring. -/
theorem exists_equitable_iff (G : SimpleGraph V) (hr : 0 < r) :
    (∃ c : V → Fin r, Equitable G c) ↔
      ∃ k : V ⊕ Fin (padCount (Fintype.card V) r) → Fin r,
        Balanced (padClass (Fintype.card V) r) k ∧
          Proper (padLeft G (padCount (Fintype.card V) r)) (padRight G _) k := by
  constructor
  · rintro ⟨c, hcp, hc⟩
    set D := univ.filter fun j : Fin r =>
      (univ.filter fun v => c v = j).card ≠ padClass (Fintype.card V) r with hD
    have hDc : D.card = padCount (Fintype.card V) r := card_deficient hr hc
    refine ⟨Sum.elim c (D.orderEmbOfFin hDc), fun j => ?_,
      (proper_pad_iff _).2 ⟨hcp, fun i i' h => (D.orderEmbOfFin hDc).injective.ne h⟩⟩
    refine (card_class_elim c _ j).trans ?_
    have hmem : j ∈ D ↔ (univ.filter fun v => c v = j).card ≠ padClass (Fintype.card V) r := by
      rw [hD, mem_filter]
      simp only [mem_univ, true_and]
    have hemb : (univ.filter fun i => D.orderEmbOfFin hDc i = j).card = if j ∈ D then 1 else 0 := by
      rw [card_filter, ← sum_image (f := fun x => if x = j then 1 else 0)
        fun x _ y _ h => (D.orderEmbOfFin hDc).injective h, image_orderEmbOfFin_univ,
        sum_ite_eq']
    rw [hemb]
    have := class_bounds hr hc j
    split_ifs with h
    · have := hmem.1 h
      omega
    · have := mt hmem.2 h
      omega
  · rintro ⟨k, hkb, hkp⟩
    obtain ⟨h1, h2⟩ := (proper_pad_iff k).1 hkp
    have hcls : ∀ j, (univ.filter fun v => k (.inl v) = j).card ≤
          padClass (Fintype.card V) r ∧
        padClass (Fintype.card V) r ≤ (univ.filter fun v => k (.inl v) = j).card + 1 := by
      intro j
      have hb := hkb j
      rw [card_filter_sum] at hb
      have hle : (univ.filter fun i => k (.inr i) = j).card ≤ 1 :=
        card_le_one.2 fun i hi i' hi' => by
          by_contra hne
          exact h2 i i' hne ((mem_filter.1 hi).2.trans (mem_filter.1 hi').2.symm)
      omega
    exact ⟨fun v => k (.inl v), h1, fun i j => by
      show (univ.filter fun v => k (.inl v) = i).card ≤
        (univ.filter fun v => k (.inl v) = j).card + 1
      have := hcls i
      have := hcls j
      omega⟩

end Equiv

/-! ### Treedepth of the padded graph -/

section Forest

variable {V : Type u} {G : SimpleGraph V} {d : ℕ} (F : ElimForest V G.Adj d) (q : ℕ)

/-- Parents in the padded forest: the forest of `G`, and a path through the clique. -/
def padParent : V ⊕ Fin q → Option (V ⊕ Fin q)
  | .inl v => (F.parent v).map .inl
  | .inr i => if (i : ℕ) = 0 then none else some (.inr ⟨i - 1, by have := i.isLt; omega⟩)

/-- Depths in the padded forest. -/
def padDepth : V ⊕ Fin q → ℕ
  | .inl v => F.depth v
  | .inr i => i + 1

theorem anc_padParent_inl {v w : V} (h : Anc F.parent v w) :
    Anc (padParent F q) (.inl v) (.inl w) :=
  Relation.ReflTransGen.lift (p := fun a b => padParent F q a = some b) Sum.inl
    (fun a b hab => by simp [Function.onFun, padParent, hab]) _ _ h

theorem anc_padParent_inr (i : ℕ) (hi : i < q) : ∀ (j : ℕ) (hj : j < q), i ≤ j →
    Anc (padParent F q) (.inr ⟨j, hj⟩) (.inr ⟨i, hi⟩)
  | 0, _, hij => by
    obtain rfl : i = 0 := by omega
    exact Relation.ReflTransGen.refl
  | j + 1, hj, hij => by
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.head (by simp [padParent])
        (anc_padParent_inr i hi j (by omega) (by omega))

/-- The padded forest: an elimination forest of depth `max d q` for the padded graph. -/
def padForest : ElimForest (V ⊕ Fin q) (padAdj G q) (max d q) where
  parent := padParent F q
  depth := padDepth F q
  depth_root x hx := by
    match x, hx with
    | .inl v, hx => exact F.depth_root v (by simpa [padParent] using hx)
    | .inr i, hx =>
      have : (i : ℕ) = 0 := by
        by_contra h
        simp [padParent, h] at hx
      show (i : ℕ) + 1 = 1
      omega
  depth_parent x y hxy := by
    match x, hxy with
    | .inl v, hxy =>
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hxy
      exact F.depth_parent v w hw
    | .inr i, hxy =>
      have h : (i : ℕ) ≠ 0 := by
        intro h
        simp [padParent, h] at hxy
      simp only [padParent, h, ↓reduceIte, Option.some.injEq] at hxy
      subst hxy
      show (i : ℕ) + 1 = (i - 1) + 1 + 1
      omega
  depth_le x := by
    match x with
    | .inl v => exact (F.depth_le v).trans (le_max_left _ _)
    | .inr i =>
      show (i : ℕ) + 1 ≤ max d q
      have := i.isLt
      omega
  comparable x y hxy := by
    match x, y, hxy with
    | .inl v, .inl w, hxy =>
      exact (F.comparable v w hxy).imp (anc_padParent_inl F q) (anc_padParent_inl F q)
    | .inr i, .inr j, _ =>
      rcases le_total (i : ℕ) j with h | h
      · exact Or.inr (anc_padParent_inr F q i i.isLt j j.isLt h)
      · exact Or.inl (anc_padParent_inr F q j j.isLt i i.isLt h)
    | .inl _, .inr _, hxy => exact False.elim hxy
    | .inr _, .inl _, hxy => exact False.elim hxy

/-- Padding raises treedepth to at most `max d q`. -/
theorem treedepthLE_pad (h : TreedepthLE G.Adj d) (q : ℕ) :
    TreedepthLE (EdgeAdj (padLeft G q) (padRight G q)) (max d q) :=
  let ⟨F⟩ := h
  ⟨(padForest F q).mono (fun _ _ h => padAdj_of_edgeAdj h) le_rfl⟩

end Forest

end HasseTreedepth
