import Mathlib.Logic.Relation
import Mathlib.Data.Nat.Notation

/-!
# Treedepth and Hasse diagrams

A rooted forest is given by parent pointers and depths: roots have depth `1` and a child is one
deeper than its parent, so following parents always ends at a root. `Anc parent x y` says that
`y` is `x` or an ancestor of `x`. An elimination forest of a graph makes the two ends of every
edge ancestor and descendant; the graph has treedepth at most `d` (`TreedepthLE`) when it has an
elimination forest of depth at most `d`. This is the usual definition: the treedepth of a graph
is the least height of a rooted forest whose closure contains the graph.

The Hasse diagram (cover graph) of a strict order joins `x` and `y` when one covers the other.
For the transitive closure of a relation `R`, every cover is an `R`-step (`gen_of_covers`), so
an elimination forest for `R` is one for the Hasse diagram.
-/

namespace HasseTreedepth

section Forest

variable {X : Type*}

/-- `y` is `x` or an ancestor of `x`. -/
def Anc (parent : X → Option X) : X → X → Prop :=
  Relation.ReflTransGen (fun a b => parent a = some b)

/-- An elimination forest of depth at most `d` for the graph with adjacency `adj`. -/
structure ElimForest (X : Type*) (adj : X → X → Prop) (d : ℕ) where
  /-- The parent of a vertex; roots have none. -/
  parent : X → Option X
  /-- The depth of a vertex; roots have depth `1`. -/
  depth : X → ℕ
  depth_root : ∀ x, parent x = none → depth x = 1
  depth_parent : ∀ x y, parent x = some y → depth x = depth y + 1
  depth_le : ∀ x, depth x ≤ d
  comparable : ∀ x y, adj x y → Anc parent x y ∨ Anc parent y x

/-- Treedepth at most `d`. -/
def TreedepthLE (adj : X → X → Prop) (d : ℕ) : Prop := Nonempty (ElimForest X adj d)

theorem ElimForest.depth_pos {adj : X → X → Prop} {d : ℕ} (F : ElimForest X adj d) (x : X) :
    1 ≤ F.depth x := by
  cases h : F.parent x with
  | none =>
    have := F.depth_root x h
    omega
  | some y =>
    have := F.depth_parent x y h
    omega

/-- The same forest serves a smaller graph and a larger depth bound. -/
def ElimForest.mono {adj adj' : X → X → Prop} {d d' : ℕ} (F : ElimForest X adj d)
    (hadj : ∀ x y, adj' x y → adj x y ∨ adj y x) (hd : d ≤ d') : ElimForest X adj' d' where
  parent := F.parent
  depth := F.depth
  depth_root := F.depth_root
  depth_parent := F.depth_parent
  depth_le x := Nat.le_trans (F.depth_le x) hd
  comparable x y h := (hadj x y h).elim (F.comparable x y) fun h' => (F.comparable y x h').symm

theorem TreedepthLE.mono {adj adj' : X → X → Prop} {d d' : ℕ} (h : TreedepthLE adj d)
    (hadj : ∀ x y, adj' x y → adj x y ∨ adj y x) (hd : d ≤ d') : TreedepthLE adj' d' :=
  let ⟨F⟩ := h
  ⟨F.mono hadj hd⟩

end Forest

section Hasse

variable {X : Type*}

/-- `y` covers `x` in `lt`. -/
def Covers (lt : X → X → Prop) (x y : X) : Prop := lt x y ∧ ∀ z, lt x z → ¬ lt z y

/-- Adjacency in the Hasse diagram (cover graph) of `lt`. -/
def HasseAdj (lt : X → X → Prop) (x y : X) : Prop := Covers lt x y ∨ Covers lt y x

/-- A cover in a transitive closure is a generating step. -/
theorem gen_of_covers {R : X → X → Prop} {x y : X} (h : Covers (Relation.TransGen R) x y) :
    R x y := by
  obtain ⟨hxy, hmin⟩ := h
  cases hxy with
  | single h => exact h
  | tail hxz hzy => exact absurd (Relation.TransGen.single hzy) (hmin _ hxz)

/-- The Hasse diagram of a transitive closure lies in the generating graph. -/
theorem hasseAdj_transGen {R : X → X → Prop} {x y : X}
    (h : HasseAdj (Relation.TransGen R) x y) : R x y ∨ R y x :=
  h.imp gen_of_covers gen_of_covers

end Hasse

end HasseTreedepth
