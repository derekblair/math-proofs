import MathProofs.HasseTreedepth.FellowsReduction
import MathProofs.HasseTreedepth.Main
import Mathlib.Data.FinEnum

/-!
# Explicit enumerations and decision procedures

The queries of the corollary write graphs and posets as matrices. This needs an explicit
enumeration of their vertices and elements, and a decision procedure for their relations. This
file gives both, as instances, with no choice.

* **Enumerations** (`FinEnum`, Mathlib): of the Booleans (`false`, `true`), of the colors of
  Fellows et al. (along `Color.equiv`), of the vertices of their Equitable Coloring instance (darts,
  their children, the grandchildren, the padding vertices and the colors), and of the gadget poset
  (along `Elem.equivModel`, with the padded edges as a subtype of pairs).
* **Decision procedures** (`DecidableRel`): adjacency in a disjoint sum of graphs, in `listJoin`, in
  the gadget forest and in `Fellows.eqGraph`; the order of the gadget poset through its explicit
  form `prec_iff` (`up x ≤ down y` or `Loc x y`, with `Loc` decided by `locB`).
-/

universe u v

namespace HasseTreedepth

/-- The Booleans, enumerated as `false, true`. -/
instance instFinEnumBool : FinEnum Bool := FinEnum.ofList [false, true] fun b => by cases b <;> simp

/-! ### Graphs -/

/-- Adjacency in a disjoint sum of graphs. -/
instance instDecidableRelSumAdj {V : Type u} {W : Type v} (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (G ⊕g H).Adj
  | .inl a, .inl b => inferInstanceAs (Decidable (G.Adj a b))
  | .inr a, .inr b => inferInstanceAs (Decidable (H.Adj a b))
  | .inl _, .inr _ => isFalse (by simp)
  | .inr _, .inl _ => isFalse (by simp)

/-- Adjacency in the join with the colors. -/
instance instDecidableRelListJoinAdj {V : Type u} {C : Type v} (H : SimpleGraph V)
    (L : V → Finset C) [DecidableRel H.Adj] [DecidableEq C] : DecidableRel (listJoin H L).Adj
  | .inl a, .inl b => inferInstanceAs (Decidable (H.Adj a b))
  | .inl a, .inr c => inferInstanceAs (Decidable (c ∉ L a))
  | .inr c, .inl a => inferInstanceAs (Decidable (c ∉ L a))
  | .inr c, .inr c' => inferInstanceAs (Decidable (c ≠ c'))

/-- Adjacency in the gadget forest of the selection gadgets. -/
instance Selection.instDecidableRelGraphAdj {D U : Type*} [DecidableEq D] [DecidableEq U]
    (own : U → D) (z : ℕ) : DecidableRel (Selection.graph own z).Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel fun a b => Selection.parent own z a = some b).Adj)

namespace Fellows

/-- The colors of Fellows et al., enumerated along `Color.equiv`. -/
instance instFinEnumColor (k : ℕ) : FinEnum (Color k) := FinEnum.ofEquiv _ (Color.equiv k)

variable {W : Type} [Fintype W] [LinearOrder W] [FinEnum W] (G : SimpleGraph W)
  [DecidableRel G.Adj] {k : ℕ} (col : W → Fin k)

instance instFinEnumDart : FinEnum (Dart G col) :=
  inferInstanceAs (FinEnum {d : W × W // G.Adj d.1 d.2 ∧ col d.1 ≠ col d.2})

instance instFinEnumGrand : FinEnum (Grand G col) :=
  inferInstanceAs (FinEnum (Σ d : Dart G col, Σ c : Fin k, Σ p : Bool, Fin (cnt G col d c p)))

instance instFinEnumNVert : FinEnum (NVert G col) :=
  inferInstanceAs (FinEnum (Dart G col ⊕ (Dart G col × Fin (Z1 W + 1)) ⊕ Grand G col))

instance instFinEnumPadVert : FinEnum (PadVert (NVert G col) (target G col)) := inferInstance

/-- **The vertices of the instance of Fellows et al., enumerated.** Irreducible: unification
must not unfold the enumeration. -/
@[irreducible] instance instFinEnumEVert : FinEnum (EVert G col) :=
  inferInstanceAs (FinEnum ((NVert G col ⊕ PadVert (NVert G col) (target G col)) ⊕ Color k))

instance instDecidableRelForestAdj : DecidableRel (forest G col).Adj :=
  inferInstanceAs (DecidableRel (Selection.graph (own G col) (Z1 W)).Adj)

/-- **Adjacency in the instance of Fellows et al., decided.** -/
instance instDecidableRelEqGraphAdj : DecidableRel (eqGraph G col).Adj :=
  inferInstanceAs (DecidableRel
    (listJoin (padGraph (forest G col) (target G col)) (padLists (lists G col) (target G col))).Adj)

end Fellows

/-! ### The gadget poset -/

namespace Elem

variable {V : Type} {E : Type} {r p s : ℕ}

/-- The elements of the gadget, enumerated along `equivModel`. Irreducible: unification must not
unfold the enumeration. -/
@[irreducible] instance instFinEnum [FinEnum V] [FinEnum E] : FinEnum (Elem V E r p s) :=
  FinEnum.ofEquiv _ equivModel

end Elem

open Elem

section Order

variable {V : Type u} {E : Type v} {r p s : ℕ} (left right : E → V)

/-- The relations `Loc` as a Boolean function. -/
def locB [DecidableEq V] [DecidableEq E] : Elem V E r p s → Elem V E r p s → Bool
  | colorLeaf i _, colorTop i' => decide (i = i')
  | colorLeaf i _, lower _ i' => decide (i = i')
  | colorTop i, lower _ i' => decide (i = i')
  | lower w i, upper w' i' => decide (w = w' ∧ i = i')
  | lower w i, pair e k l => decide ((left e = w ∧ k = i) ∨ (right e = w ∧ l = i))
  | upper w i, pair e k l => decide ((left e = w ∧ k = i) ∨ (right e = w ∧ l = i))
  | vertexLeaf w _, vertexTop w' => decide (w = w')
  | vertexLeaf w _, upper w' _ => decide (w = w')
  | vertexTop w, upper w' _ => decide (w = w')
  | edgeLeaf e _, edgeTop e' => decide (e = e')
  | edgeLeaf e _, pair e' _ _ => decide (e = e')
  | edgeTop e, pair e' _ _ => decide (e = e')
  | _, _ => false

theorem locB_iff [DecidableEq V] [DecidableEq E] (x y : Elem V E r p s) :
    locB left right x y = true ↔ Loc left right x y := by
  cases x <;> cases y <;> simp [locB, Loc]

instance instDecidableRelLoc [DecidableEq V] [DecidableEq E] :
    DecidableRel (Loc (r := r) (p := p) (s := s) left right) := fun x y =>
  decidable_of_iff _ (locB_iff left right x y)

/-- **The order of the gadget poset, decided** through its explicit form. -/
instance instDecidableRelPrec [DecidableEq V] [DecidableEq E] :
    DecidableRel (prec (r := r) (p := p) (s := s) left right) := fun x y =>
  decidable_of_iff (up x ≤ down y ∨ Loc left right x y) prec_iff.symm

end Order

end HasseTreedepth
