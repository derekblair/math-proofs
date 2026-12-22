import MathProofs.Erdos151.RamseyClassFast

/-! Representatives 2620 to 2622 of the count triple (7, 19, 37) at 131 edges.
Every representative is a configuration with one leaf whose certificate the kernel
checks in parts: the entries, the unknowns in chunks (by the values of their positions and
the bit masks of their lists), and the remaining conditions. The unknowns are listed once;
the chunks are cuts of that list. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
representative 2620. A private group that is empty is not listed. -/
def base3_2620 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {0, 5}, {2, 5}, {3, 5}, {4, 5}, {0, 1, 4}],
   [7, 4, 4, 4, 4, 3, 1, 2, 2, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_2620_nz : NeZero base3_2620.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_2620_U : List (Fin base3_2620.n × Fin base3_2620.n) :=
  [((0 : Fin 11), (0 : Fin 11)), ((0 : Fin 11), (1 : Fin 11)), ((0 : Fin 11), (2 : Fin 11)), ((0 : Fin 11), (3 : Fin 11)), ((0 : Fin 11), (4 : Fin 11)), ((0 : Fin 11), (5 : Fin 11)), ((0 : Fin 11), (6 : Fin 11)), ((0 : Fin 11), (7 : Fin 11)), ((0 : Fin 11), (8 : Fin 11)), ((0 : Fin 11), (9 : Fin 11)), ((0 : Fin 11), (10 : Fin 11)), ((1 : Fin 11), (0 : Fin 11)), ((1 : Fin 11), (2 : Fin 11)), ((1 : Fin 11), (3 : Fin 11)), ((1 : Fin 11), (4 : Fin 11)), ((1 : Fin 11), (5 : Fin 11)), ((1 : Fin 11), (7 : Fin 11)), ((1 : Fin 11), (8 : Fin 11)), ((1 : Fin 11), (9 : Fin 11)), ((2 : Fin 11), (0 : Fin 11)), ((2 : Fin 11), (1 : Fin 11)), ((2 : Fin 11), (3 : Fin 11)), ((2 : Fin 11), (4 : Fin 11)), ((2 : Fin 11), (5 : Fin 11)), ((2 : Fin 11), (6 : Fin 11)), ((2 : Fin 11), (7 : Fin 11)), ((2 : Fin 11), (8 : Fin 11)), ((2 : Fin 11), (9 : Fin 11)), ((3 : Fin 11), (0 : Fin 11)), ((3 : Fin 11), (1 : Fin 11)), ((3 : Fin 11), (2 : Fin 11)), ((3 : Fin 11), (4 : Fin 11)), ((3 : Fin 11), (5 : Fin 11)), ((3 : Fin 11), (6 : Fin 11)), ((3 : Fin 11), (8 : Fin 11)), ((3 : Fin 11), (9 : Fin 11)), ((3 : Fin 11), (10 : Fin 11)), ((4 : Fin 11), (0 : Fin 11)), ((4 : Fin 11), (1 : Fin 11)), ((4 : Fin 11), (2 : Fin 11)), ((4 : Fin 11), (3 : Fin 11)), ((4 : Fin 11), (5 : Fin 11)), ((4 : Fin 11), (6 : Fin 11)), ((4 : Fin 11), (7 : Fin 11)), ((4 : Fin 11), (9 : Fin 11)), ((4 : Fin 11), (10 : Fin 11)), ((5 : Fin 11), (0 : Fin 11)), ((5 : Fin 11), (1 : Fin 11)), ((5 : Fin 11), (2 : Fin 11)), ((5 : Fin 11), (3 : Fin 11)), ((5 : Fin 11), (4 : Fin 11)), ((5 : Fin 11), (6 : Fin 11)), ((5 : Fin 11), (7 : Fin 11)), ((5 : Fin 11), (8 : Fin 11)), ((6 : Fin 11), (0 : Fin 11)), ((6 : Fin 11), (2 : Fin 11)), ((6 : Fin 11), (3 : Fin 11)), ((6 : Fin 11), (4 : Fin 11)), ((6 : Fin 11), (5 : Fin 11)), ((7 : Fin 11), (0 : Fin 11)), ((7 : Fin 11), (1 : Fin 11)), ((7 : Fin 11), (2 : Fin 11)), ((7 : Fin 11), (4 : Fin 11)), ((7 : Fin 11), (5 : Fin 11)), ((7 : Fin 11), (10 : Fin 11)), ((8 : Fin 11), (0 : Fin 11)), ((8 : Fin 11), (1 : Fin 11)), ((8 : Fin 11), (2 : Fin 11)), ((8 : Fin 11), (3 : Fin 11)), ((8 : Fin 11), (5 : Fin 11)), ((8 : Fin 11), (10 : Fin 11)), ((9 : Fin 11), (0 : Fin 11)), ((9 : Fin 11), (1 : Fin 11)), ((9 : Fin 11), (2 : Fin 11)), ((9 : Fin 11), (3 : Fin 11)), ((9 : Fin 11), (4 : Fin 11)), ((10 : Fin 11), (0 : Fin 11)), ((10 : Fin 11), (3 : Fin 11)), ((10 : Fin 11), (4 : Fin 11)), ((10 : Fin 11), (7 : Fin 11)), ((10 : Fin 11), (8 : Fin 11))]

theorem base3_2620_unknowns : base3_2620.unknownList = base3_2620_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_2620_leaf : List (Row 11 × ℤ) :=
  [
    (.pos (.cap 0), 5), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 5), 1), (.pos (.floor {4} [0, 5]), 3), (.pos (.floor {0, 2} [0, 1, 3]), 1),
    (.pos (.floor {0, 3} [0, 1, 4]), 1), (.pos (.floor {1, 2} [0, 2, 3]), 1), (.pos (.floor {1, 3} [0, 2, 4]), 1),
    (.pos (.floor {3, 4} [0, 4, 5]), 1), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 10]), 2), (.pos (.contact 0 1), 2),
    (.pos (.contact 0 2), 2), (.pos (.contact 0 3), 3), (.pos (.contact 0 4), 2),
    (.pos (.pair 3 5 (none : Option (Fin 11))), 1), (.pos (.sees 0 5 [6, 7, 8, 9]), 5), (.pos (.sees 1 5 [6, 7, 8, 9]), 1),
    (.pos (.sees 2 5 [6, 7, 8, 9]), 1), (.pos (.sees 5 5 [6, 7, 8, 9]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_2620_leafM : List (List ℕ) :=
  [[], [], [], [], [33], [11], [19], [13], [21], [49], [1063], [], [], [], [], [], [960], [960], [960], [960]]

/-- The masks are those of the entries. -/
theorem base3_2620_leafM_ok : base3_2620_leafM = base3_2620_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_2620_plainE : base3_2620.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_2620_inj : Function.Injective base3_2620.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_2620_ok : Leaf.okPart base3_2620 [] base3_2620_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_2620_chunk0 : Leaf.unkPartM base3_2620_leaf base3_2620_leafM (List.take 32 base3_2620_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_2620_chunk1 : Leaf.unkPartM base3_2620_leaf base3_2620_leafM (List.take 32 (List.drop 32 base3_2620_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_2620_chunk2 : Leaf.unkPartM base3_2620_leaf base3_2620_leafM (List.take 32 (List.drop 64 base3_2620_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_2620_rest : Leaf.restPart base3_2620 base3_2620_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_2620_checked : Leaf.check base3_2620 [] base3_2620_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_2620) (ok := base3_2620_leaf) (chunks := [(List.take 32 base3_2620_U), (List.take 32 (List.drop 32 base3_2620_U)), (List.take 32 (List.drop 64 base3_2620_U))]) base3_2620_ok rfl ?_ base3_2620_leafM_ok ?_ base3_2620_rest
  · rw [base3_2620_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2620_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2620_chunk1
    rcases List.mem_singleton.mp hc with rfl
    exact base3_2620_chunk2

/-- The labels, the sizes of their classes and the ordered edge total of
representative 2621. A private group that is empty is not listed. -/
def base3_2621 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {2, 5}, {3, 5}, {4, 5}, {0, 1, 4}],
   [7, 4, 4, 4, 4, 3, 3, 2, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_2621_nz : NeZero base3_2621.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_2621_U : List (Fin base3_2621.n × Fin base3_2621.n) :=
  [((0 : Fin 10), (0 : Fin 10)), ((0 : Fin 10), (1 : Fin 10)), ((0 : Fin 10), (2 : Fin 10)), ((0 : Fin 10), (3 : Fin 10)), ((0 : Fin 10), (4 : Fin 10)), ((0 : Fin 10), (5 : Fin 10)), ((0 : Fin 10), (6 : Fin 10)), ((0 : Fin 10), (7 : Fin 10)), ((0 : Fin 10), (8 : Fin 10)), ((0 : Fin 10), (9 : Fin 10)), ((1 : Fin 10), (0 : Fin 10)), ((1 : Fin 10), (2 : Fin 10)), ((1 : Fin 10), (3 : Fin 10)), ((1 : Fin 10), (4 : Fin 10)), ((1 : Fin 10), (5 : Fin 10)), ((1 : Fin 10), (6 : Fin 10)), ((1 : Fin 10), (7 : Fin 10)), ((1 : Fin 10), (8 : Fin 10)), ((2 : Fin 10), (0 : Fin 10)), ((2 : Fin 10), (1 : Fin 10)), ((2 : Fin 10), (3 : Fin 10)), ((2 : Fin 10), (4 : Fin 10)), ((2 : Fin 10), (5 : Fin 10)), ((2 : Fin 10), (6 : Fin 10)), ((2 : Fin 10), (7 : Fin 10)), ((2 : Fin 10), (8 : Fin 10)), ((3 : Fin 10), (0 : Fin 10)), ((3 : Fin 10), (1 : Fin 10)), ((3 : Fin 10), (2 : Fin 10)), ((3 : Fin 10), (4 : Fin 10)), ((3 : Fin 10), (5 : Fin 10)), ((3 : Fin 10), (7 : Fin 10)), ((3 : Fin 10), (8 : Fin 10)), ((3 : Fin 10), (9 : Fin 10)), ((4 : Fin 10), (0 : Fin 10)), ((4 : Fin 10), (1 : Fin 10)), ((4 : Fin 10), (2 : Fin 10)), ((4 : Fin 10), (3 : Fin 10)), ((4 : Fin 10), (5 : Fin 10)), ((4 : Fin 10), (6 : Fin 10)), ((4 : Fin 10), (8 : Fin 10)), ((4 : Fin 10), (9 : Fin 10)), ((5 : Fin 10), (0 : Fin 10)), ((5 : Fin 10), (1 : Fin 10)), ((5 : Fin 10), (2 : Fin 10)), ((5 : Fin 10), (3 : Fin 10)), ((5 : Fin 10), (4 : Fin 10)), ((5 : Fin 10), (6 : Fin 10)), ((5 : Fin 10), (7 : Fin 10)), ((6 : Fin 10), (0 : Fin 10)), ((6 : Fin 10), (1 : Fin 10)), ((6 : Fin 10), (2 : Fin 10)), ((6 : Fin 10), (4 : Fin 10)), ((6 : Fin 10), (5 : Fin 10)), ((6 : Fin 10), (9 : Fin 10)), ((7 : Fin 10), (0 : Fin 10)), ((7 : Fin 10), (1 : Fin 10)), ((7 : Fin 10), (2 : Fin 10)), ((7 : Fin 10), (3 : Fin 10)), ((7 : Fin 10), (5 : Fin 10)), ((7 : Fin 10), (9 : Fin 10)), ((8 : Fin 10), (0 : Fin 10)), ((8 : Fin 10), (1 : Fin 10)), ((8 : Fin 10), (2 : Fin 10)), ((8 : Fin 10), (3 : Fin 10)), ((8 : Fin 10), (4 : Fin 10)), ((9 : Fin 10), (0 : Fin 10)), ((9 : Fin 10), (3 : Fin 10)), ((9 : Fin 10), (4 : Fin 10)), ((9 : Fin 10), (6 : Fin 10)), ((9 : Fin 10), (7 : Fin 10))]

theorem base3_2621_unknowns : base3_2621.unknownList = base3_2621_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_2621_leaf : List (Row 10 × ℤ) :=
  [
    (.pos (.cap 0), 5), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 5), 1), (.pos (.cap 8), 1), (.pos (.floor {4} [0, 5]), 2),
    (.pos (.floor {0, 2} [0, 1, 3]), 1), (.pos (.floor {0, 3} [0, 1, 4]), 1), (.pos (.floor {1, 2} [0, 2, 3]), 1),
    (.pos (.floor {1, 3} [0, 2, 4]), 1), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 9]), 2), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 8]), 1),
    (.pos (.floor {3, 4, 5} [0, 4, 5, 7, 8]), 1), (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 2),
    (.pos (.contact 0 3), 2), (.pos (.contact 0 4), 2), (.pos (.sees 0 5 [6, 7, 8]), 4),
    (.pos (.sees 1 5 [6, 7, 8]), 1), (.pos (.sees 2 5 [6, 7, 8]), 1), (.pos (.sees 8 0 [1, 9]), 1),
    (.pos (.sees 8 1 [2, 9]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_2621_leafM : List (List ℕ) :=
  [[], [], [], [], [], [33], [11], [19], [13], [21], [551], [361], [433], [], [], [], [], [448], [448], [448], [514], [516]]

/-- The masks are those of the entries. -/
theorem base3_2621_leafM_ok : base3_2621_leafM = base3_2621_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_2621_plainE : base3_2621.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_2621_inj : Function.Injective base3_2621.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_2621_ok : Leaf.okPart base3_2621 [] base3_2621_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_2621_chunk0 : Leaf.unkPartM base3_2621_leaf base3_2621_leafM (List.take 32 base3_2621_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_2621_chunk1 : Leaf.unkPartM base3_2621_leaf base3_2621_leafM (List.take 32 (List.drop 32 base3_2621_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_2621_chunk2 : Leaf.unkPartM base3_2621_leaf base3_2621_leafM (List.take 32 (List.drop 64 base3_2621_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_2621_rest : Leaf.restPart base3_2621 base3_2621_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_2621_checked : Leaf.check base3_2621 [] base3_2621_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_2621) (ok := base3_2621_leaf) (chunks := [(List.take 32 base3_2621_U), (List.take 32 (List.drop 32 base3_2621_U)), (List.take 32 (List.drop 64 base3_2621_U))]) base3_2621_ok rfl ?_ base3_2621_leafM_ok ?_ base3_2621_rest
  · rw [base3_2621_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2621_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2621_chunk1
    rcases List.mem_singleton.mp hc with rfl
    exact base3_2621_chunk2

/-- The labels, the sizes of their classes and the ordered edge total of
representative 2622. A private group that is empty is not listed. -/
def base3_2622 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {2, 5}, {3, 5}, {4, 5}, {0, 1, 4}],
   [7, 4, 4, 4, 4, 3, 2, 2, 2, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_2622_nz : NeZero base3_2622.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_2622_U : List (Fin base3_2622.n × Fin base3_2622.n) :=
  [((0 : Fin 10), (0 : Fin 10)), ((0 : Fin 10), (1 : Fin 10)), ((0 : Fin 10), (2 : Fin 10)), ((0 : Fin 10), (3 : Fin 10)), ((0 : Fin 10), (4 : Fin 10)), ((0 : Fin 10), (5 : Fin 10)), ((0 : Fin 10), (6 : Fin 10)), ((0 : Fin 10), (7 : Fin 10)), ((0 : Fin 10), (8 : Fin 10)), ((0 : Fin 10), (9 : Fin 10)), ((1 : Fin 10), (0 : Fin 10)), ((1 : Fin 10), (2 : Fin 10)), ((1 : Fin 10), (3 : Fin 10)), ((1 : Fin 10), (4 : Fin 10)), ((1 : Fin 10), (5 : Fin 10)), ((1 : Fin 10), (6 : Fin 10)), ((1 : Fin 10), (7 : Fin 10)), ((1 : Fin 10), (8 : Fin 10)), ((2 : Fin 10), (0 : Fin 10)), ((2 : Fin 10), (1 : Fin 10)), ((2 : Fin 10), (3 : Fin 10)), ((2 : Fin 10), (4 : Fin 10)), ((2 : Fin 10), (5 : Fin 10)), ((2 : Fin 10), (6 : Fin 10)), ((2 : Fin 10), (7 : Fin 10)), ((2 : Fin 10), (8 : Fin 10)), ((3 : Fin 10), (0 : Fin 10)), ((3 : Fin 10), (1 : Fin 10)), ((3 : Fin 10), (2 : Fin 10)), ((3 : Fin 10), (4 : Fin 10)), ((3 : Fin 10), (5 : Fin 10)), ((3 : Fin 10), (7 : Fin 10)), ((3 : Fin 10), (8 : Fin 10)), ((3 : Fin 10), (9 : Fin 10)), ((4 : Fin 10), (0 : Fin 10)), ((4 : Fin 10), (1 : Fin 10)), ((4 : Fin 10), (2 : Fin 10)), ((4 : Fin 10), (3 : Fin 10)), ((4 : Fin 10), (5 : Fin 10)), ((4 : Fin 10), (6 : Fin 10)), ((4 : Fin 10), (8 : Fin 10)), ((4 : Fin 10), (9 : Fin 10)), ((5 : Fin 10), (0 : Fin 10)), ((5 : Fin 10), (1 : Fin 10)), ((5 : Fin 10), (2 : Fin 10)), ((5 : Fin 10), (3 : Fin 10)), ((5 : Fin 10), (4 : Fin 10)), ((5 : Fin 10), (6 : Fin 10)), ((5 : Fin 10), (7 : Fin 10)), ((6 : Fin 10), (0 : Fin 10)), ((6 : Fin 10), (1 : Fin 10)), ((6 : Fin 10), (2 : Fin 10)), ((6 : Fin 10), (4 : Fin 10)), ((6 : Fin 10), (5 : Fin 10)), ((6 : Fin 10), (9 : Fin 10)), ((7 : Fin 10), (0 : Fin 10)), ((7 : Fin 10), (1 : Fin 10)), ((7 : Fin 10), (2 : Fin 10)), ((7 : Fin 10), (3 : Fin 10)), ((7 : Fin 10), (5 : Fin 10)), ((7 : Fin 10), (9 : Fin 10)), ((8 : Fin 10), (0 : Fin 10)), ((8 : Fin 10), (1 : Fin 10)), ((8 : Fin 10), (2 : Fin 10)), ((8 : Fin 10), (3 : Fin 10)), ((8 : Fin 10), (4 : Fin 10)), ((9 : Fin 10), (0 : Fin 10)), ((9 : Fin 10), (3 : Fin 10)), ((9 : Fin 10), (4 : Fin 10)), ((9 : Fin 10), (6 : Fin 10)), ((9 : Fin 10), (7 : Fin 10))]

theorem base3_2622_unknowns : base3_2622.unknownList = base3_2622_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_2622_leaf : List (Row 10 × ℤ) :=
  [
    (.pos (.cap 0), 5), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 5), 1), (.pos (.cap 8), 1), (.pos (.floor {4} [0, 5]), 2),
    (.pos (.floor {0, 2} [0, 1, 3]), 1), (.pos (.floor {0, 3} [0, 1, 4]), 1), (.pos (.floor {1, 2} [0, 2, 3]), 1),
    (.pos (.floor {1, 3} [0, 2, 4]), 1), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 9]), 2), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 8]), 1),
    (.pos (.floor {3, 4, 5} [0, 4, 5, 7, 8]), 1), (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 2),
    (.pos (.contact 0 3), 2), (.pos (.contact 0 4), 2), (.pos (.sees 0 5 [6, 7, 8]), 4),
    (.pos (.sees 1 5 [6, 7, 8]), 1), (.pos (.sees 2 5 [6, 7, 8]), 1), (.pos (.sees 8 0 [1, 9]), 1),
    (.pos (.sees 8 1 [2, 9]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_2622_leafM : List (List ℕ) :=
  [[], [], [], [], [], [33], [11], [19], [13], [21], [551], [361], [433], [], [], [], [], [448], [448], [448], [514], [516]]

/-- The masks are those of the entries. -/
theorem base3_2622_leafM_ok : base3_2622_leafM = base3_2622_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_2622_plainE : base3_2622.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_2622_inj : Function.Injective base3_2622.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_2622_ok : Leaf.okPart base3_2622 [] base3_2622_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_2622_chunk0 : Leaf.unkPartM base3_2622_leaf base3_2622_leafM (List.take 32 base3_2622_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_2622_chunk1 : Leaf.unkPartM base3_2622_leaf base3_2622_leafM (List.take 32 (List.drop 32 base3_2622_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_2622_chunk2 : Leaf.unkPartM base3_2622_leaf base3_2622_leafM (List.take 32 (List.drop 64 base3_2622_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_2622_rest : Leaf.restPart base3_2622 base3_2622_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_2622_checked : Leaf.check base3_2622 [] base3_2622_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_2622) (ok := base3_2622_leaf) (chunks := [(List.take 32 base3_2622_U), (List.take 32 (List.drop 32 base3_2622_U)), (List.take 32 (List.drop 64 base3_2622_U))]) base3_2622_ok rfl ?_ base3_2622_leafM_ok ?_ base3_2622_rest
  · rw [base3_2622_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2622_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2622_chunk1
    rcases List.mem_singleton.mp hc with rfl
    exact base3_2622_chunk2

end Erdos151
