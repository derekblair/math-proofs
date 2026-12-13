import Mathproofs.Combinatorics.SheehanBothFixedMatchings
import MathProofs.Sheehan.VertexConnectivity

/-!
# Four-vertex connectivity of the locked-matching example

The graph is defined by the original fixture's neighbour function. For
each root 0 through 3 the table lists four walks to every other vertex,
omitting their endpoints. Only the entries for a root going to itself
are unused. All adjacency and disjointness checks are kernel reductions.
-/

namespace SheehanBothFixedMatchings

open Finset Sheehan

def fixture : SimpleGraph (Fin 22) where
  Adj u v := v.val ∈ graphNeighbors u.val
  symm := ⟨by
    exact (by decide : ∀ u v : Fin 22, v.val ∈ graphNeighbors u.val → u.val ∈ graphNeighbors v.val)⟩
  loopless := ⟨by exact (by decide : ∀ u : Fin 22, u.val ∉ graphNeighbors u.val)⟩

theorem fixture_fourRegular : IsFourRegularSimple fixture := by
  classical
  intro v
  rw [SimpleGraph.degree]
  have h : fixture.neighborFinset v =
      univ.filter (fun w : Fin 22 => w.val ∈ graphNeighbors v.val) := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, mem_filter, and_iff_right (mem_univ _)]
    rfl
  rw [h]
  exact (by decide : ∀ u : Fin 22,
    (univ.filter fun w : Fin 22 => w.val ∈ graphNeighbors u.val).card = 4) v

private def roots : Fin 4 ↪ Fin 22 := Fin.castLEEmb (by decide)

private def routes : Fin 4 → Fin 22 → Fin 4 → List (Fin 22) :=
  ![![![[], [], [], []],
      ![[], [3, 2], [9, 13, 12], [21, 20]],
      ![[1], [3], [9, 13, 12], [21, 20, 11]],
      ![[1, 2], [], [9, 10, 5, 4], [21, 18, 17, 8]],
      ![[1, 2, 11, 10, 5], [3], [9, 8, 7], [21, 14, 15, 16, 6]],
      ![[1, 2, 11, 10], [3, 4], [9, 8, 7, 6], [21, 14, 15, 16]],
      ![[1, 2, 11, 10, 5], [3, 4], [9, 8, 7], [21, 14, 15, 16]],
      ![[1, 2, 11, 10], [3, 4], [9, 8], [21, 14, 15, 16, 6]],
      ![[1, 12, 13, 17], [3], [9], [21, 20, 11, 10, 7]],
      ![[1, 12, 13], [3, 8], [], [21, 20, 11, 10]],
      ![[1, 2, 11], [3, 4, 5], [9], [21, 18, 17, 8, 7]],
      ![[1, 12], [3, 2], [9, 10], [21, 20]],
      ![[1], [3, 2], [9, 13], [21, 20, 11]],
      ![[1, 12], [3, 8, 17], [9], [21, 14]],
      ![[1, 12, 13], [3, 2, 11, 20, 19], [9, 8, 17, 16, 15], [21]],
      ![[1, 20, 19], [3, 4, 5, 16], [9, 13, 14], [21, 18]],
      ![[1, 12, 13, 17], [3, 4, 5], [9, 8, 7, 6], [21, 14, 15]],
      ![[1, 12, 13], [3, 8], [9, 10, 5, 16], [21, 18]],
      ![[1, 20, 19], [3, 8, 17], [9, 13, 14, 15], [21]],
      ![[1, 20], [3, 8, 17, 18], [9, 10, 5, 16, 15], [21, 14]],
      ![[1], [3, 2, 11], [9, 13, 14, 19], [21]],
      ![[1, 20], [3, 8, 17, 18], [9, 13, 14], []]],
    ![![[], [2, 3], [12, 13, 9], [20, 21]],
      ![[], [], [], []],
      ![[0, 3], [], [12], [20, 11]],
      ![[0], [2], [12, 13, 9, 8], [20, 11, 10, 5, 4]],
      ![[0, 3], [2, 11, 10, 5], [12, 13, 9, 8, 7], [20, 19, 15, 16, 6]],
      ![[0, 9, 8, 7, 6], [2, 3, 4], [12, 11, 10], [20, 19, 15, 16]],
      ![[0, 9, 8, 7], [2, 3, 4], [12, 11, 10, 5], [20, 19, 15, 16]],
      ![[0, 3, 4], [2, 11, 10], [12, 13, 9, 8], [20, 19, 15, 16, 6]],
      ![[0, 3], [2, 11, 10, 7], [12, 13, 9], [20, 19, 18, 17]],
      ![[0], [2, 3, 8], [12, 13], [20, 11, 10]],
      ![[0, 9], [2, 11], [12, 13, 17, 8, 7], [20, 19, 15, 16, 5]],
      ![[0, 9, 10], [2], [12], [20]],
      ![[0, 9, 13], [2], [], [20, 11]],
      ![[0, 9], [2, 3, 8, 17], [12], [20, 19, 14]],
      ![[0, 21], [2, 3, 8, 9, 13], [12, 11, 10, 5, 16, 15], [20, 19]],
      ![[0, 21, 14], [2, 3, 4, 5, 16], [12, 13, 17, 18], [20, 19]],
      ![[0, 3, 4, 6], [2, 11, 10, 5], [12, 13, 17], [20, 19, 15]],
      ![[0, 21, 18], [2, 3, 8], [12, 13], [20, 19, 15, 16]],
      ![[0, 21], [2, 3, 8, 17], [12, 13, 14, 15], [20, 19]],
      ![[0, 21, 14], [2, 3, 8, 17, 18], [12, 11, 10, 5, 16, 15], [20]],
      ![[0, 21], [2, 11], [12, 13, 14, 19], []],
      ![[0], [2, 3, 8, 17, 18], [12, 13, 14], [20]]],
    ![![[1], [3], [11, 20, 21], [12, 13, 9]],
      ![[], [3, 0], [11, 20], [12]],
      ![[], [], [], []],
      ![[1, 0], [], [11, 10, 5, 4], [12, 13, 9, 8]],
      ![[1, 0, 9, 8, 7], [3], [11, 10, 5], [12, 13, 17, 16, 6]],
      ![[1, 0, 9, 10], [3, 4], [11, 20, 19, 15, 16], [12, 13, 17, 8, 7, 6]],
      ![[1, 0, 9, 8, 7], [3, 4], [11, 10, 5], [12, 13, 17, 16]],
      ![[1, 0, 9, 8], [3, 4], [11, 10], [12, 13, 17, 16, 6]],
      ![[1, 0, 9], [3], [11, 10, 7], [12, 13, 17]],
      ![[1, 0], [3, 8], [11, 10], [12, 13]],
      ![[1, 0, 9], [3, 4, 5], [11], [12, 13, 17, 8, 7]],
      ![[1, 20], [3, 0, 9, 10], [], [12]],
      ![[1], [3, 0, 9, 13], [11], []],
      ![[1, 0, 9], [3, 8, 17], [11, 20, 19, 14], [12]],
      ![[1, 0, 21], [3, 4, 5, 16, 15], [11, 20, 19], [12, 13]],
      ![[1, 20, 19], [3, 0, 21, 14], [11, 10, 5, 16], [12, 13, 17, 18]],
      ![[1, 20, 19, 15], [3, 4, 5], [11, 10, 7, 6], [12, 13, 17]],
      ![[1, 0, 9, 8], [3, 4, 5, 16], [11, 20, 19, 18], [12, 13]],
      ![[1, 0, 21], [3, 8, 17], [11, 20, 19], [12, 13, 14, 15]],
      ![[1, 20], [3, 0, 21, 14], [11, 10, 5, 16, 15], [12, 13, 17, 18]],
      ![[1], [3, 0, 21], [11], [12, 13, 14, 19]],
      ![[1, 0], [3, 8, 17, 18], [11, 20], [12, 13, 14]]],
    ![![[], [2, 1], [4, 5, 10, 9], [8, 17, 18, 21]],
      ![[0], [2], [4, 5, 10, 11, 12], [8, 17, 18, 19, 20]],
      ![[0, 1], [], [4, 5, 10, 11], [8, 9, 13, 12]],
      ![[], [], [], []],
      ![[0, 9, 10, 5], [2, 12, 13, 17, 16, 6], [], [8, 7]],
      ![[0, 9, 10], [2, 12, 13, 17, 16], [4], [8, 7, 6]],
      ![[0, 9, 10, 5], [2, 12, 13, 17, 16], [4], [8, 7]],
      ![[0, 9, 10], [2, 12, 13, 17, 16, 6], [4], [8]],
      ![[0, 9], [2, 11, 10, 7], [4, 5, 16, 17], []],
      ![[0], [2, 12, 13], [4, 5, 10], [8]],
      ![[0, 9], [2, 11], [4, 5], [8, 7]],
      ![[0, 1, 20], [2], [4, 5, 10], [8, 9, 13, 12]],
      ![[0, 1], [2], [4, 5, 10, 11], [8, 9, 13]],
      ![[0, 21, 14], [2, 12], [4, 5, 10, 9], [8, 17]],
      ![[0, 21], [2, 12, 13], [4, 5, 16, 15], [8, 17, 18, 19]],
      ![[0, 21, 14], [2, 1, 20, 19], [4, 5, 16], [8, 17, 18]],
      ![[0, 21, 14, 15], [2, 11, 10, 5], [4, 6], [8, 17]],
      ![[0, 21, 18], [2, 12, 13], [4, 5, 16], [8]],
      ![[0, 21], [2, 1, 20, 19], [4, 5, 16, 15], [8, 17]],
      ![[0, 1, 20], [2, 12, 13, 14], [4, 5, 16, 15], [8, 17, 18]],
      ![[0, 21], [2, 1], [4, 5, 10, 11], [8, 17, 18, 19]],
      ![[0], [2, 1, 20], [4, 5, 16, 15, 14], [8, 17, 18]]]]

private def check (x y : Fin 22) : List (Fin 22) → Bool
  | [] => decide (y.val ∈ graphNeighbors x.val)
  | z :: l => decide (z.val ∈ graphNeighbors x.val) && check z y l

private lemma sound (x y : Fin 22) (l : List (Fin 22)) (h : check x y l = true) :
    FourVertexConnected.Via fixture x y l := by
  induction l generalizing x with
  | nil => exact (show y.val ∈ graphNeighbors x.val from of_decide_eq_true h)
  | cons z l ih =>
    rw [check, Bool.and_eq_true] at h
    exact ⟨(show z.val ∈ graphNeighbors x.val from of_decide_eq_true h.1), ih z h.2⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem walks :
    ∀ i y, roots i ≠ y → ∀ j, check (roots i) y (routes i y j) = true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem separate :
    ∀ i y a b, a ≠ b → ∀ z ∈ routes i y a, z ∉ routes i y b := by decide

theorem fixture_fourVertexConnected : FourVertexConnected fixture :=
  FourVertexConnected.of_routes fixture (by decide) roots routes
    (fun i y h j => sound _ _ _ (walks i y h j)) separate

end SheehanBothFixedMatchings
