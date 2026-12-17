import MathProofs.C12Sharp.Statement
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-! Attainments at small caps, separate from the proof for large caps.
The order-seven table is the C8 dossier's degree-three example.
The last two tables are from C12CirculantWitnesses. -/
namespace C12Sharp.Small
open SimpleGraph

theorem no_cycle_of_small_order {n : Nat} (small : n < 12) (G : SimpleGraph (Fin n)) :
    ¬ ∃ x : Fin n, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 12 := by
  intro h
  obtain ⟨⟨f,_⟩,inj⟩ := (SimpleGraph.cycleGraph_isContained_iff (by decide : 2 < 12)).mpr h
  have c := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fin] at c
  omega

private def graph {n : ℕ} [NeZero n] (t : List (List (Fin n)))
    (sym : ∀ i j : Fin n, j ∈ t[i.val]! → i ∈ t[j.val]!)
    (irr : ∀ i : Fin n, i ∉ t[i.val]!) : SimpleGraph (Fin n) where
  Adj i j := j ∈ t[i.val]!
  symm := ⟨fun {i j} => sym i j⟩
  loopless := ⟨fun i => irr i⟩

private instance {n : ℕ} [NeZero n] (t : List (List (Fin n))) (sym irr) :
    DecidableRel (graph t sym irr).Adj :=
  fun i j => inferInstanceAs (Decidable (j ∈ t[i.val]!))

private theorem realizes {n d m : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (small : n < 12) (cap : ∀ v, G.degree v ≤ d)
    (strong : ∀ a b c e, G.Adj a b → G.Adj c e →
      a = c ∨ a = e ∨ b = c ∨ b = e ∨ G.Adj a c ∨ G.Adj a e ∨ G.Adj b c ∨ G.Adj b e)
    (count : G.edgeFinset.card = m) : m ∈ sizes d := by
  refine ⟨Fin n, inferInstance, G, inferInstance, G.edgeFinset, cap,
    no_cycle_of_small_order small G, Finset.Subset.refl _, ?_, count⟩
  intro a b c e u v
  exact strong a b c e (mem_edgeFinset.mp u) (mem_edgeFinset.mp v)

set_option maxRecDepth 50000

private def rows0 : List (List (Fin 1)) :=
  [[]]

theorem cap0 : 0 ∈ sizes 0 :=
  realizes (graph rows0 (by decide +kernel) (by decide +kernel))
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows1 : List (List (Fin 2)) :=
  [[1],
   [0]]

theorem cap1 : 1 ∈ sizes 1 :=
  realizes (graph rows1 (by decide +kernel) (by decide +kernel))
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows2 : List (List (Fin 5)) :=
  [[1, 4],
   [0, 2],
   [1, 3],
   [2, 4],
   [0, 3]]

theorem cap2 : 5 ∈ sizes 2 :=
  realizes (graph rows2 (by decide +kernel) (by decide +kernel))
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows3 : List (List (Fin 7)) :=
  [[1, 2, 4],
   [0, 3, 5],
   [0, 3, 5],
   [1, 2, 6],
   [0, 5, 6],
   [1, 2, 4],
   [3, 4]]

theorem cap3 : 10 ∈ sizes 3 :=
  realizes (graph rows3 (by decide +kernel) (by decide +kernel))
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows4 : List (List (Fin 10)) :=
  [[1, 4, 6, 9],
   [0, 2, 5, 7],
   [1, 3, 6, 8],
   [2, 4, 7, 9],
   [0, 3, 5, 8],
   [1, 4, 6, 9],
   [0, 2, 5, 7],
   [1, 3, 6, 8],
   [2, 4, 7, 9],
   [0, 3, 5, 8]]

theorem cap4 : 20 ∈ sizes 4 :=
  realizes (graph rows4 (by decide +kernel) (by decide +kernel))
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows5 : List (List (Fin 11)) :=
  [[1, 4, 7, 10],
   [0, 2, 5, 8, 10],
   [1, 3, 4, 6, 9],
   [2, 4, 5, 7, 10],
   [0, 2, 3, 5, 8],
   [1, 3, 4, 6, 9],
   [2, 5, 7, 8, 10],
   [0, 3, 6, 8, 9],
   [1, 4, 6, 7, 9],
   [2, 5, 7, 8, 10],
   [0, 1, 3, 6, 9]]

theorem cap5 : 27 ∈ sizes 5 :=
  realizes (graph rows5 (by decide +kernel) (by decide +kernel))
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows6 : List (List (Fin 11)) :=
  [[1, 2, 4, 7, 9, 10],
   [0, 2, 3, 5, 8, 10],
   [0, 1, 3, 4, 6, 9],
   [1, 2, 4, 5, 7, 10],
   [0, 2, 3, 5, 6, 8],
   [1, 3, 4, 6, 7, 9],
   [2, 4, 5, 7, 8, 10],
   [0, 3, 5, 6, 8, 9],
   [1, 4, 6, 7, 9, 10],
   [0, 2, 5, 7, 8, 10],
   [0, 1, 3, 6, 8, 9]]

theorem cap6 : 33 ∈ sizes 6 :=
  realizes (graph rows6 (by decide +kernel) (by decide +kernel))
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end C12Sharp.Small
