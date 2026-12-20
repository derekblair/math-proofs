import MathProofs.HasseTreedepth.Gaps

/-!
# The pieces of one gap

Sticks, stalks and petal families as finite sets, the decomposition of the forced elements of
the color, vertex and edge gaps, and the extension counts of single blocks. Inside one gap the
order is the local relation `Loc` (`prec_iff_loc_of_gap`).
-/

universe u v

namespace HasseTreedepth

open Elem Finset

section Defs

variable {V : Type u} {E : Type v} {r p s : ℕ}

/-- The stick of gap `j`. -/
def stickSet (j : Fin (r + 2)) : Finset (Elem V E r p s) :=
  univ.map ⟨fun a => stick j a, fun _ _ h => (Elem.stick.inj h).2⟩

/-- The leaves of the stalk of color `i`. -/
def colorLeaves (i : Fin r) : Finset (Elem V E r p s) :=
  univ.map ⟨fun a => colorLeaf i a, fun _ _ h => (Elem.colorLeaf.inj h).2⟩

/-- The leaves of the stalk of vertex `w`. -/
def vertexLeaves (w : V) : Finset (Elem V E r p s) :=
  univ.map ⟨fun a => vertexLeaf w a, fun _ _ h => (Elem.vertexLeaf.inj h).2⟩

/-- The leaves of the stalk of edge `e`. -/
def edgeLeaves (e : E) : Finset (Elem V E r p s) :=
  univ.map ⟨fun a => edgeLeaf e a, fun _ _ h => (Elem.edgeLeaf.inj h).2⟩

/-- The petals `lower w i` for `w ∈ U`. -/
def lowerSet (U : Finset V) (i : Fin r) : Finset (Elem V E r p s) :=
  U.map ⟨fun w => lower w i, fun _ _ h => (Elem.lower.inj h).1⟩

/-- The petals `lower w (k w)`. -/
def lowerSetK [Fintype V] (k : V → Fin r) : Finset (Elem V E r p s) :=
  univ.map ⟨fun w => lower w (k w), fun _ _ h => (Elem.lower.inj h).1⟩

/-- The petals `upper w (k w)`. -/
def upperSet [Fintype V] (k : V → Fin r) : Finset (Elem V E r p s) :=
  univ.map ⟨fun w => upper w (k w), fun _ _ h => (Elem.upper.inj h).1⟩

/-- The petals `pair e (k (left e)) (k (right e))`. -/
def pairSet [Fintype E] (left right : E → V) (k : V → Fin r) : Finset (Elem V E r p s) :=
  univ.map ⟨fun e => pair e (k (left e)) (k (right e)), fun _ _ h => (Elem.pair.inj h).1⟩

theorem mem_stickSet {j : Fin (r + 2)} {x : Elem V E r p s} :
    x ∈ stickSet j ↔ ∃ a, x = stick j a := by
  simp only [stickSet, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩

theorem mem_colorLeaves {i : Fin r} {x : Elem V E r p s} :
    x ∈ colorLeaves i ↔ ∃ a, x = colorLeaf i a := by
  simp only [colorLeaves, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩

theorem mem_vertexLeaves {w : V} {x : Elem V E r p s} :
    x ∈ vertexLeaves w ↔ ∃ a, x = vertexLeaf w a := by
  simp only [vertexLeaves, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩

theorem mem_edgeLeaves {e : E} {x : Elem V E r p s} :
    x ∈ edgeLeaves e ↔ ∃ a, x = edgeLeaf e a := by
  simp only [edgeLeaves, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩

theorem mem_lowerSet {U : Finset V} {i : Fin r} {x : Elem V E r p s} :
    x ∈ lowerSet U i ↔ ∃ w ∈ U, x = lower w i := by
  simp only [lowerSet, Finset.mem_map]
  exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩⟩

theorem mem_lowerSetK [Fintype V] {k : V → Fin r} {x : Elem V E r p s} :
    x ∈ lowerSetK k ↔ ∃ w, x = lower w (k w) := by
  simp only [lowerSetK, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩

theorem mem_upperSet [Fintype V] {k : V → Fin r} {x : Elem V E r p s} :
    x ∈ upperSet k ↔ ∃ w, x = upper w (k w) := by
  simp only [upperSet, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩

theorem mem_pairSet [Fintype E] {left right : E → V} {k : V → Fin r}
    {x : Elem V E r p s} :
    x ∈ pairSet left right k ↔ ∃ e, x = pair e (k (left e)) (k (right e)) := by
  simp only [pairSet, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩

theorem card_stickSet (j : Fin (r + 2)) : (stickSet j : Finset (Elem V E r p s)).card = p - 1 := by
  simp [stickSet]

theorem card_colorLeaves (i : Fin r) :
    (colorLeaves i : Finset (Elem V E r p s)).card = p - s - 1 := by
  simp [colorLeaves]

theorem card_vertexLeaves (w : V) :
    (vertexLeaves w : Finset (Elem V E r p s)).card = p - 2 := by
  simp [vertexLeaves]

theorem card_edgeLeaves (e : E) : (edgeLeaves e : Finset (Elem V E r p s)).card = p - 2 := by
  simp [edgeLeaves]

theorem card_lowerSet (U : Finset V) (i : Fin r) :
    (lowerSet U i : Finset (Elem V E r p s)).card = U.card := by
  simp [lowerSet]

theorem card_upperSet [Fintype V] (k : V → Fin r) :
    (upperSet k : Finset (Elem V E r p s)).card = Fintype.card V := by
  simp [upperSet]

theorem card_lowerSetK [Fintype V] (k : V → Fin r) :
    (lowerSetK k : Finset (Elem V E r p s)).card = Fintype.card V := by
  simp [lowerSetK]

theorem card_pairSet [Fintype E] (left right : E → V) (k : V → Fin r) :
    (pairSet left right k : Finset (Elem V E r p s)).card = Fintype.card E := by
  simp [pairSet]

end Defs

section Gap

variable {V : Type u} {E : Type v} [DecidableEq V] [DecidableEq E] {r p s : ℕ}
  {left right : E → V}

/-- The stalk of color `i`. -/
def colorStalk (i : Fin r) : Finset (Elem V E r p s) := colorLeaves i ∪ {colorTop i}

/-- The stalk of vertex `w`. -/
def vertexStalk (w : V) : Finset (Elem V E r p s) := vertexLeaves w ∪ {vertexTop w}

/-- The stalk of edge `e`. -/
def edgeStalk (e : E) : Finset (Elem V E r p s) := edgeLeaves e ∪ {edgeTop e}

theorem mem_colorStalk {i : Fin r} {x : Elem V E r p s} :
    x ∈ colorStalk i ↔ (∃ a, x = colorLeaf i a) ∨ x = colorTop i := by
  rw [colorStalk, Finset.mem_union, mem_colorLeaves, Finset.mem_singleton]

theorem mem_vertexStalk {w : V} {x : Elem V E r p s} :
    x ∈ vertexStalk w ↔ (∃ a, x = vertexLeaf w a) ∨ x = vertexTop w := by
  rw [vertexStalk, Finset.mem_union, mem_vertexLeaves, Finset.mem_singleton]

theorem mem_edgeStalk {e : E} {x : Elem V E r p s} :
    x ∈ edgeStalk e ↔ (∃ a, x = edgeLeaf e a) ∨ x = edgeTop e := by
  rw [edgeStalk, Finset.mem_union, mem_edgeLeaves, Finset.mem_singleton]

theorem card_colorStalk (i : Fin r) :
    (colorStalk i : Finset (Elem V E r p s)).card = p - s - 1 + 1 := by
  rw [colorStalk, Finset.card_union_of_disjoint, card_colorLeaves, Finset.card_singleton]
  rw [Finset.disjoint_singleton_right, mem_colorLeaves]
  simp

theorem card_vertexStalk (w : V) :
    (vertexStalk w : Finset (Elem V E r p s)).card = p - 2 + 1 := by
  rw [vertexStalk, Finset.card_union_of_disjoint, card_vertexLeaves, Finset.card_singleton]
  rw [Finset.disjoint_singleton_right, mem_vertexLeaves]
  simp

theorem card_edgeStalk (e : E) :
    (edgeStalk e : Finset (Elem V E r p s)).card = p - 2 + 1 := by
  rw [edgeStalk, Finset.card_union_of_disjoint, card_edgeLeaves, Finset.card_singleton]
  rw [Finset.disjoint_singleton_right, mem_edgeLeaves]
  simp

omit [DecidableEq V] [DecidableEq E] in
theorem not_loc_stick_left (j : Fin (r + 2)) (a : Fin (p - 1)) (y : Elem V E r p s) :
    ¬ Loc left right (stick j a) y := by
  cases y <;> simp [Loc]

omit [DecidableEq V] [DecidableEq E] in
theorem not_loc_stick_right (x : Elem V E r p s) (j : Fin (r + 2)) (a : Fin (p - 1)) :
    ¬ Loc left right x (stick j a) := by
  cases x <;> simp [Loc]

/-- The forced elements of a color gap. -/
theorem forced_color [Fintype V] [Fintype E] (i : Fin r) :
    (Forced i : Finset (Elem V E r p s)) = stickSet (i.castLE (by omega)) ∪ colorStalk i := by
  ext x
  rw [mem_Forced, Finset.mem_union, mem_stickSet, mem_colorStalk]
  cases x <;> simp [Elem.petal, down, Fin.ext_iff] <;> omega

/-- The forced elements of the vertex gap. -/
theorem forced_vertex [Fintype V] [Fintype E] :
    (Forced r : Finset (Elem V E r p s)) =
      stickSet ⟨r, by omega⟩ ∪ univ.biUnion (fun w => vertexStalk w) := by
  ext x
  rw [mem_Forced, Finset.mem_union, mem_stickSet, Finset.mem_biUnion]
  simp only [Finset.mem_univ, true_and, mem_vertexStalk]
  cases x <;> simp [Elem.petal, down, Fin.ext_iff] <;> omega

/-- The forced elements of the edge gap. -/
theorem forced_edge [Fintype V] [Fintype E] :
    (Forced (r + 1) : Finset (Elem V E r p s)) =
      stickSet ⟨r + 1, by omega⟩ ∪ univ.biUnion (fun e => edgeStalk e) := by
  ext x
  rw [mem_Forced, Finset.mem_union, mem_stickSet, Finset.mem_biUnion]
  simp only [Finset.mem_univ, true_and, mem_edgeStalk]
  cases x <;> simp [Elem.petal, down, Fin.ext_iff] <;> omega

omit [DecidableEq V] [DecidableEq E] in
/-- Inside gap `ℓ` the order is the local relation. -/
theorem prec_iff_loc_of_gap {ℓ : ℕ} (hℓ : ℓ ≤ r + 2) {x y : Elem V E r p s}
    (hx : x.petal = true ∨ (x.petal = false ∧ down x = 2 * ℓ + 1))
    (hy : down y ≤ 2 * ℓ + 1) : prec left right x y ↔ Loc left right x y := by
  apply prec_iff_loc
  rcases hx with hx | ⟨hxp, hxd⟩
  · rw [up_of_petal hx]
    omega
  · cases ha : x.isAnchor
    · rw [up_of_forced hxp ha]
      omega
    · obtain ⟨i, rfl⟩ := eq_anchor_of_isAnchor ha
      rw [down_anchor] at hxd
      omega

/-- The gap-`ℓ` bounds hold on `Forced ℓ ∪ P` for admissible `P`. -/
theorem gap_bounds [Fintype V] [Fintype E] {ℓ : ℕ} {Pl P : Finset (Elem V E r p s)}
    (hP : P ⊆ Avail ℓ Pl) {x : Elem V E r p s} (hx : x ∈ Forced ℓ ∪ P) :
    (x.petal = true ∨ (x.petal = false ∧ down x = 2 * ℓ + 1)) ∧ down x ≤ 2 * ℓ + 1 := by
  rcases Finset.mem_union.1 hx with hx | hx
  · have := mem_Forced.1 hx
    exact ⟨Or.inr this, this.2.le⟩
  · have := mem_Avail.1 (hP hx)
    exact ⟨Or.inl this.1, this.2.2⟩

/-- Separation inside a gap only needs the local relation. -/
theorem separated_of_gap [Fintype V] [Fintype E] {ℓ : ℕ} (hℓ : ℓ ≤ r + 2)
    {Pl P A B : Finset (Elem V E r p s)} (hP : P ⊆ Avail ℓ Pl) (hA : A ⊆ Forced ℓ ∪ P) (hB : B ⊆ Forced ℓ ∪ P)
    (h : ∀ a ∈ A, ∀ b ∈ B, ¬ Loc left right a b ∧ ¬ Loc left right b a) :
    Separated (prec left right) A B := by
  intro a ha b hb
  have hga := gap_bounds hP (hA ha)
  have hgb := gap_bounds hP (hB hb)
  rw [prec_iff_loc_of_gap hℓ hga.1 hgb.2, prec_iff_loc_of_gap hℓ hgb.1 hga.2]
  exact h a ha b hb

omit [DecidableEq V] [DecidableEq E] in
theorem prec_of_loc {x y : Elem V E r p s} (h : Loc left right x y) : prec left right x y :=
  prec_iff.2 (Or.inr h)

omit [DecidableEq V] [DecidableEq E] in
theorem not_prec_of {x y : Elem V E r p s} (h1 : down y < up x) (h2 : ¬ Loc left right x y) :
    ¬ prec left right x y := by
  rw [prec_iff_loc h1]
  exact h2

theorem extCount_stickSet (j : Fin (r + 2)) :
    extCount (prec left right) (stickSet j : Finset (Elem V E r p s)) = (p - 1).factorial := by
  rw [extCount_antichain, card_stickSet]
  intro a ha b hb
  obtain ⟨a', rfl⟩ := mem_stickSet.1 ha
  obtain ⟨b', rfl⟩ := mem_stickSet.1 hb
  exact not_prec_of (by simp only [down, up]; omega) (not_loc_stick_left _ _ _)

/-- A color block: the stalk and the chosen petals `lower w i`. -/
theorem extCount_colorBlock (i : Fin r) (U : Finset V) :
    extCount (prec left right) (colorStalk i ∪ lowerSet U i : Finset (Elem V E r p s)) =
      (p - s - 1).factorial * U.card.factorial := by
  have hsplit : (colorStalk i ∪ lowerSet U i : Finset (Elem V E r p s)) =
      colorLeaves i ∪ ({colorTop i} ∪ lowerSet U i) := by
    rw [colorStalk, Finset.union_assoc]
  have hL : extCount (prec left right) (lowerSet U i : Finset (Elem V E r p s)) =
      U.card.factorial := by
    rw [extCount_antichain, card_lowerSet]
    intro a ha b hb
    obtain ⟨w, -, rfl⟩ := mem_lowerSet.1 ha
    obtain ⟨w', -, rfl⟩ := mem_lowerSet.1 hb
    exact not_prec_of (by simp only [down, up]; omega) (by simp [Loc])
  rw [hsplit, extCount_union_of_below, extCount_union_of_below, extCount_singleton, hL,
    extCount_antichain, card_colorLeaves, one_mul]
  · intro a ha b hb
    obtain ⟨a', rfl⟩ := mem_colorLeaves.1 ha
    obtain ⟨b', rfl⟩ := mem_colorLeaves.1 hb
    exact not_prec_of (by simp only [down, up]; omega) (by simp [Loc])
  · rw [Finset.disjoint_singleton_left, mem_lowerSet]
    simp
  · intro a ha b hb
    rw [Finset.mem_singleton] at ha
    subst ha
    obtain ⟨w, -, rfl⟩ := mem_lowerSet.1 hb
    exact prec_of_loc (by simp [Loc])
  · rw [Finset.disjoint_union_right, Finset.disjoint_singleton_right, mem_colorLeaves]
    refine ⟨by simp, ?_⟩
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨a', rfl⟩ := mem_colorLeaves.1 ha
    obtain ⟨w, -, h⟩ := mem_lowerSet.1 hb
    exact absurd h (by simp)
  · intro a ha b hb
    obtain ⟨a', rfl⟩ := mem_colorLeaves.1 ha
    rcases Finset.mem_union.1 hb with hb | hb
    · rw [Finset.mem_singleton] at hb
      subst hb
      exact prec_of_loc (by simp [Loc])
    · obtain ⟨w, -, rfl⟩ := mem_lowerSet.1 hb
      exact prec_of_loc (by simp [Loc])

/-- A vertex block: the stalk of `w` and one petal `upper w i`. -/
theorem extCount_vertexBlock (w : V) (i : Fin r) :
    extCount (prec left right) (vertexStalk w ∪ {upper w i} : Finset (Elem V E r p s)) =
      (p - 2).factorial := by
  have hsplit : (vertexStalk w ∪ {upper w i} : Finset (Elem V E r p s)) =
      vertexLeaves w ∪ ({vertexTop w} ∪ {upper w i}) := by
    rw [vertexStalk, Finset.union_assoc]
  rw [hsplit, extCount_union_of_below, extCount_union_of_below, extCount_singleton,
    extCount_singleton, extCount_antichain, card_vertexLeaves, mul_one, mul_one]
  · intro a ha b hb
    obtain ⟨a', rfl⟩ := mem_vertexLeaves.1 ha
    obtain ⟨b', rfl⟩ := mem_vertexLeaves.1 hb
    exact not_prec_of (by simp only [down, up]; omega) (by simp [Loc])
  · simp
  · intro a ha b hb
    rw [Finset.mem_singleton] at ha hb
    subst ha
    subst hb
    exact prec_of_loc (by simp [Loc])
  · rw [Finset.disjoint_union_right, Finset.disjoint_singleton_right,
      Finset.disjoint_singleton_right, mem_vertexLeaves, mem_vertexLeaves]
    simp
  · intro a ha b hb
    obtain ⟨a', rfl⟩ := mem_vertexLeaves.1 ha
    rcases Finset.mem_union.1 hb with hb | hb <;> rw [Finset.mem_singleton] at hb <;> subst hb <;>
      exact prec_of_loc (by simp [Loc])

/-- An edge block: the stalk of `e` and one petal `pair e i j`. -/
theorem extCount_edgeBlock (e : E) (i j : Fin r) :
    extCount (prec left right) (edgeStalk e ∪ {pair e i j} : Finset (Elem V E r p s)) =
      (p - 2).factorial := by
  have hsplit : (edgeStalk e ∪ {pair e i j} : Finset (Elem V E r p s)) =
      edgeLeaves e ∪ ({edgeTop e} ∪ {pair e i j}) := by
    rw [edgeStalk, Finset.union_assoc]
  rw [hsplit, extCount_union_of_below, extCount_union_of_below, extCount_singleton,
    extCount_singleton, extCount_antichain, card_edgeLeaves, mul_one, mul_one]
  · intro a ha b hb
    obtain ⟨a', rfl⟩ := mem_edgeLeaves.1 ha
    obtain ⟨b', rfl⟩ := mem_edgeLeaves.1 hb
    exact not_prec_of (by simp only [down, up]; omega) (by simp [Loc])
  · simp
  · intro a ha b hb
    rw [Finset.mem_singleton] at ha hb
    subst ha
    subst hb
    exact prec_of_loc (by simp [Loc])
  · rw [Finset.disjoint_union_right, Finset.disjoint_singleton_right,
      Finset.disjoint_singleton_right, mem_edgeLeaves, mem_edgeLeaves]
    simp
  · intro a ha b hb
    obtain ⟨a', rfl⟩ := mem_edgeLeaves.1 ha
    rcases Finset.mem_union.1 hb with hb | hb <;> rw [Finset.mem_singleton] at hb <;> subst hb <;>
      exact prec_of_loc (by simp [Loc])

end Gap

end HasseTreedepth
