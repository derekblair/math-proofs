import Mathlib

/-!
# Multicolored cliques of a `k`-partite graph

A `PartiteGraph k` has color classes `V i` of vertices, each carrying distinct positive codes at
most `N`, and an edge set between every two classes.  A multicolored clique picks one vertex of
every color class so that every two picked vertices are adjacent.  `mcliques G` is the finset of
multicolored cliques and `mcliqueCount G` its cardinal.  `Pair k` is the type of color pairs
`(i, j)` with `i < j`; it has `k.choose 2` elements.
-/

namespace HasseStarForest.PartiteClique

/-- The color pairs `(i, j)` with `i < j`. -/
abbrev Pair (k : ℕ) := {p : Fin k × Fin k // p.1 < p.2}

theorem card_pair (k : ℕ) : Fintype.card (Pair k) = k.choose 2 := by
  rw [Fintype.card_subtype]
  have h := Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin k)))
  simp only [Finset.univ_product_univ, Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- A `k`-partite graph: color classes `V i` of vertices, each with distinct positive codes at
most `N`, and an edge set from every class to every other class. -/
structure PartiteGraph (k : ℕ) where
  /-- The color classes. -/
  V : Fin k → Type
  [Vfin : ∀ i, Fintype (V i)]
  [Vdec : ∀ i, DecidableEq (V i)]
  /-- The code of a vertex: a positive integer, distinct on each color class. -/
  code : (i : Fin k) → V i → ℕ
  code_pos : ∀ i x, 0 < code i x
  code_inj : ∀ i, Function.Injective (code i)
  /-- A common upper bound of the codes. -/
  N : ℕ
  code_le : ∀ i x, code i x ≤ N
  /-- The edges from color `i` to color `j`.  Only `edgeSet i j` with `i < j` is used. -/
  edgeSet : (i j : Fin k) → Finset (V i × V j)

instance {k : ℕ} (G : PartiteGraph k) (i : Fin k) : Fintype (G.V i) := G.Vfin i

instance {k : ℕ} (G : PartiteGraph k) (i : Fin k) : DecidableEq (G.V i) := G.Vdec i

instance {k : ℕ} (G : PartiteGraph k) : ∀ i, Fintype (G.V i) := G.Vfin

/-- A multicolored clique: one vertex of every color, adjacent across every pair of colors. -/
def IsMClique {k : ℕ} (G : PartiteGraph k) (f : ∀ i, G.V i) : Prop :=
  ∀ i j : Fin k, i < j → (f i, f j) ∈ G.edgeSet i j

open Classical in
/-- The multicolored cliques of `G`. -/
noncomputable def mcliques {k : ℕ} (G : PartiteGraph k) : Finset (∀ i, G.V i) :=
  Finset.univ.filter fun f => ∀ i j : Fin k, i < j → (f i, f j) ∈ G.edgeSet i j

open Classical in
/-- The number of multicolored cliques of `G`. -/
noncomputable def mcliqueCount {k : ℕ} (G : PartiteGraph k) : ℕ :=
  Fintype.card {f : ∀ i, G.V i // IsMClique G f}

theorem mcliqueCount_card {k : ℕ} (G : PartiteGraph k) : (mcliques G).card = mcliqueCount G := by
  classical
  unfold mcliqueCount mcliques
  rw [Fintype.card_subtype]
  congr 1
  ext f
  simp [IsMClique]

theorem mem_mcliques {k : ℕ} {G : PartiteGraph k} {f : ∀ i, G.V i} :
    f ∈ mcliques G ↔ IsMClique G f := by
  classical
  simp [mcliques, IsMClique]

end HasseStarForest.PartiteClique
