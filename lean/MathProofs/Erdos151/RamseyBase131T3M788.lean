import MathProofs.Erdos151.RamseyClassFast

/-! Representatives 15760 to 15777 of the count triple (7, 19, 37) at 131 edges.
Every representative is a configuration with one leaf whose certificate the kernel
checks in parts: the entries, the unknowns in chunks (by the values of their positions and
the bit masks of their lists), and the remaining conditions. The unknowns are listed once;
the chunks are cuts of that list. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15760. A private group that is empty is not listed. -/
def base3_15760 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {1, 2}, {1, 3}, {2, 3}, {4, 5}, {0, 1, 4}, {0, 3, 5}],
   [7, 4, 3, 3, 3, 3, 3, 2, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_15760_nz : NeZero base3_15760.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_15760_U : List (Fin base3_15760.n × Fin base3_15760.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (7 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (1 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (6 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (7 : Fin 13))]

theorem base3_15760_unknowns : base3_15760.unknownList = base3_15760_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_15760_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 5), (.pos (.cap 2), 3), (.pos (.cap 3), 3),
    (.pos (.cap 4), 2), (.pos (.cap 5), 1), (.pos (.cap 7), 1),
    (.pos (.floor {1, 2} [0, 2, 3, 7]), 1), (.pos (.floor {1, 3} [0, 2, 4, 8]), 1), (.pos (.floor {2, 3} [0, 3, 4, 9]), 1),
    (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 7, 8, 9]), 3), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 8]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 9]), 1),
    (.pos (.floor {0, 1, 2, 4} [0, 1, 2, 3, 5, 7, 11]), 1), (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 7, 10]), 1), (.pos (.contact 0 1), 4),
    (.pos (.contact 0 5), 2), (.pos (.pair 1 3 (none : Option (Fin 13))), 1), (.pos (.pair 2 6 (none : Option (Fin 13))), 1),
    (.pos (.pair 3 6 (none : Option (Fin 13))), 1), (.pos (.pair 4 5 (none : Option (Fin 13))), 1), (.pos (.sees 0 5 [6, 10, 12]), 4),
    (.pos (.sees 2 0 [1, 11, 12]), 2), (.pos (.sees 2 4 [5, 10, 11]), 1), (.pos (.sees 2 5 [6, 10, 12]), 1),
    (.pos (.sees 3 0 [1, 11, 12]), 1), (.pos (.sees 3 4 [5, 10, 11]), 1), (.pos (.sees 3 5 [6, 10, 12]), 1),
    (.pos (.sees 4 0 [1, 11, 12]), 2), (.pos (.sees 4 5 [6, 10, 12]), 2), (.pos (.sees 12 2 [3, 7, 9]), 1),
    (.pos (.sees 12 4 [5, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_15760_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [141], [277], [537], [925], [309], [569], [2223], [1261], [], [], [], [], [], [], [5184], [6146], [3104], [5184], [6146], [3104], [5184], [6146], [5184], [648], [3104]]

/-- The masks are those of the entries. -/
theorem base3_15760_leafM_ok : base3_15760_leafM = base3_15760_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_15760_plainE : base3_15760.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_15760_inj : Function.Injective base3_15760.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_15760_ok : Leaf.okPart base3_15760 [] base3_15760_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_15760_chunk0 : Leaf.unkPartM base3_15760_leaf base3_15760_leafM (List.take 32 base3_15760_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_15760_chunk1 : Leaf.unkPartM base3_15760_leaf base3_15760_leafM (List.take 32 (List.drop 32 base3_15760_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_15760_chunk2 : Leaf.unkPartM base3_15760_leaf base3_15760_leafM (List.take 32 (List.drop 64 base3_15760_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_15760_chunk3 : Leaf.unkPartM base3_15760_leaf base3_15760_leafM (List.take 32 (List.drop 96 base3_15760_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_15760_rest : Leaf.restPart base3_15760 base3_15760_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_15760_checked : Leaf.check base3_15760 [] base3_15760_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_15760) (ok := base3_15760_leaf) (chunks := [(List.take 32 base3_15760_U), (List.take 32 (List.drop 32 base3_15760_U)), (List.take 32 (List.drop 64 base3_15760_U)), (List.take 32 (List.drop 96 base3_15760_U))]) base3_15760_ok rfl ?_ base3_15760_leafM_ok ?_ base3_15760_rest
  · rw [base3_15760_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15760_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15760_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15760_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_15760_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15761. A private group that is empty is not listed. -/
def base3_15761 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {1, 2}, {1, 3}, {2, 3}, {4, 5}, {0, 3, 4}, {0, 3, 5}],
   [7, 4, 3, 3, 3, 3, 3, 2, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_15761_nz : NeZero base3_15761.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_15761_U : List (Fin base3_15761.n × Fin base3_15761.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (7 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (1 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (6 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (7 : Fin 13))]

theorem base3_15761_unknowns : base3_15761.unknownList = base3_15761_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_15761_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 20), (.pos (.cap 2), 10), (.pos (.cap 3), 8),
    (.pos (.cap 4), 10), (.pos (.cap 5), 1), (.pos (.cap 6), 3),
    (.pos (.cap 8), 2), (.pos (.cap 9), 2), (.pos (.floor {1, 2} [0, 2, 3, 7]), 4),
    (.pos (.floor {1, 3} [0, 2, 4, 8]), 2), (.pos (.floor {4, 5} [0, 5, 6, 10]), 4), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 7, 8, 9]), 10),
    (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 7]), 1), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 7]), 3), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 8]), 2),
    (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 8]), 4), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 9]), 3), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 9]), 3),
    (.pos (.floor {0, 1, 3, 4} [0, 1, 2, 4, 5, 8, 11]), 1), (.pos (.floor {0, 1, 3, 5} [0, 1, 2, 4, 6, 8, 12]), 1), (.pos (.floor {0, 2, 3, 5} [0, 1, 3, 4, 6, 9, 12]), 2),
    (.pos (.contact 0 1), 16), (.pos (.contact 0 2), 2), (.pos (.pair 1 2 (none : Option (Fin 13))), 4),
    (.pos (.pair 1 3 (none : Option (Fin 13))), 3), (.pos (.pair 2 5 (none : Option (Fin 13))), 2), (.pos (.sees 0 2 [3, 7, 9]), 2),
    (.pos (.sees 0 3 [4, 8, 9, 11, 12]), 2), (.pos (.sees 0 4 [5, 10, 11]), 10), (.pos (.sees 0 5 [6, 10, 12]), 6),
    (.pos (.sees 2 0 [1, 11, 12]), 4), (.pos (.sees 2 4 [5, 10, 11]), 5), (.pos (.sees 2 5 [6, 10, 12]), 5),
    (.pos (.sees 3 0 [1, 11, 12]), 3), (.pos (.sees 3 4 [5, 10, 11]), 5), (.pos (.sees 3 5 [6, 10, 12]), 3),
    (.pos (.sees 4 0 [1, 11, 12]), 6), (.pos (.sees 4 4 [5, 10, 11]), 5), (.pos (.sees 4 5 [6, 10, 12]), 3),
    (.pos (.sees 9 1 [2, 7, 8]), 2), (.pos (.sees 10 3 [4, 8, 9, 11, 12]), 2), (.pos (.sees 11 5 [6, 10, 12]), 3),
    (.pos (.sees 12 4 [5, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_15761_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [141], [277], [1121], [925], [173], [205], [309], [341], [569], [601], [2359], [4439], [4699], [], [], [], [], [], [648], [6928], [3104], [5184], [6146], [3104], [5184], [6146], [3104], [5184], [6146], [3104], [5184], [388], [6928], [5184], [3104]]

/-- The masks are those of the entries. -/
theorem base3_15761_leafM_ok : base3_15761_leafM = base3_15761_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_15761_plainE : base3_15761.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_15761_inj : Function.Injective base3_15761.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_15761_ok : Leaf.okPart base3_15761 [] base3_15761_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_15761_chunk0 : Leaf.unkPartM base3_15761_leaf base3_15761_leafM (List.take 32 base3_15761_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_15761_chunk1 : Leaf.unkPartM base3_15761_leaf base3_15761_leafM (List.take 32 (List.drop 32 base3_15761_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_15761_chunk2 : Leaf.unkPartM base3_15761_leaf base3_15761_leafM (List.take 32 (List.drop 64 base3_15761_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_15761_chunk3 : Leaf.unkPartM base3_15761_leaf base3_15761_leafM (List.take 32 (List.drop 96 base3_15761_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_15761_rest : Leaf.restPart base3_15761 base3_15761_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_15761_checked : Leaf.check base3_15761 [] base3_15761_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_15761) (ok := base3_15761_leaf) (chunks := [(List.take 32 base3_15761_U), (List.take 32 (List.drop 32 base3_15761_U)), (List.take 32 (List.drop 64 base3_15761_U)), (List.take 32 (List.drop 96 base3_15761_U))]) base3_15761_ok rfl ?_ base3_15761_leafM_ok ?_ base3_15761_rest
  · rw [base3_15761_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15761_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15761_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15761_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_15761_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15762. A private group that is empty is not listed. -/
def base3_15762 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {1, 2}, {1, 3}, {2, 3}, {4, 5}, {0, 3, 4}, {0, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 2, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_15762_nz : NeZero base3_15762.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_15762_U : List (Fin base3_15762.n × Fin base3_15762.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (7 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (1 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (6 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (9 : Fin 13))]

theorem base3_15762_unknowns : base3_15762.unknownList = base3_15762_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_15762_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 10), (.pos (.cap 2), 5), (.pos (.cap 3), 4),
    (.pos (.cap 4), 5), (.pos (.cap 5), 2), (.pos (.cap 8), 1),
    (.pos (.cap 9), 1), (.pos (.floor {1, 2} [0, 2, 3, 7]), 2), (.pos (.floor {1, 3} [0, 2, 4, 8]), 1),
    (.pos (.floor {4, 5} [0, 5, 6, 10]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 7, 8, 9]), 5), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 7]), 2),
    (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 8]), 2), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 8]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 10]), 1),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 9]), 2), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 9]), 1), (.pos (.floor {0, 1, 3, 4} [0, 1, 2, 4, 5, 8, 11]), 1),
    (.pos (.floor {0, 2, 3, 4} [0, 1, 3, 4, 5, 9, 11]), 1), (.pos (.contact 0 1), 8), (.pos (.pair 1 2 (none : Option (Fin 13))), 3),
    (.pos (.pair 1 3 (none : Option (Fin 13))), 3), (.pos (.pair 1 4 (none : Option (Fin 13))), 2), (.pos (.sees 0 2 [3, 7, 9]), 1),
    (.pos (.sees 0 3 [4, 8, 9, 11]), 1), (.pos (.sees 0 4 [5, 10, 11, 12]), 2), (.pos (.sees 0 5 [6, 10, 12]), 6),
    (.pos (.sees 2 0 [1, 11, 12]), 1), (.pos (.sees 2 4 [5, 10, 11, 12]), 1), (.pos (.sees 2 5 [6, 10, 12]), 3),
    (.pos (.sees 3 4 [5, 10, 11, 12]), 1), (.pos (.sees 3 5 [6, 10, 12]), 3), (.pos (.sees 4 0 [1, 11, 12]), 1),
    (.pos (.sees 4 4 [5, 10, 11, 12]), 1), (.pos (.sees 4 5 [6, 10, 12]), 3), (.pos (.sees 9 1 [2, 7, 8]), 1),
    (.pos (.sees 10 3 [4, 8, 9, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_15762_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [141], [277], [1121], [925], [173], [309], [341], [1125], [569], [601], [2359], [2619], [], [], [], [], [648], [2832], [7200], [5184], [6146], [7200], [5184], [7200], [5184], [6146], [7200], [5184], [388], [2832]]

/-- The masks are those of the entries. -/
theorem base3_15762_leafM_ok : base3_15762_leafM = base3_15762_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_15762_plainE : base3_15762.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_15762_inj : Function.Injective base3_15762.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_15762_ok : Leaf.okPart base3_15762 [] base3_15762_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_15762_chunk0 : Leaf.unkPartM base3_15762_leaf base3_15762_leafM (List.take 32 base3_15762_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_15762_chunk1 : Leaf.unkPartM base3_15762_leaf base3_15762_leafM (List.take 32 (List.drop 32 base3_15762_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_15762_chunk2 : Leaf.unkPartM base3_15762_leaf base3_15762_leafM (List.take 32 (List.drop 64 base3_15762_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_15762_chunk3 : Leaf.unkPartM base3_15762_leaf base3_15762_leafM (List.take 32 (List.drop 96 base3_15762_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_15762_rest : Leaf.restPart base3_15762 base3_15762_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_15762_checked : Leaf.check base3_15762 [] base3_15762_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_15762) (ok := base3_15762_leaf) (chunks := [(List.take 32 base3_15762_U), (List.take 32 (List.drop 32 base3_15762_U)), (List.take 32 (List.drop 64 base3_15762_U)), (List.take 32 (List.drop 96 base3_15762_U))]) base3_15762_ok rfl ?_ base3_15762_leafM_ok ?_ base3_15762_rest
  · rw [base3_15762_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15762_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15762_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15762_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_15762_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15763. A private group that is empty is not listed. -/
def base3_15763 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {1, 2}, {1, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 1, 3}, {0, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_15763_nz : NeZero base3_15763.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_15763_U : List (Fin base3_15763.n × Fin base3_15763.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (7 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (1 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base3_15763_unknowns : base3_15763.unknownList = base3_15763_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_15763_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 2), 2), (.pos (.cap 3), 2),
    (.pos (.cap 4), 1), (.pos (.cap 8), 1), (.pos (.paircap 11 12), 1),
    (.pos (.floor {1, 2} [0, 2, 3, 7]), 3), (.pos (.floor {2, 4} [0, 3, 5, 9]), 1), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 8, 12]), 1),
    (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 7, 8]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 8, 10]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 9]), 1),
    (.pos (.contact 0 1), 3), (.pos (.contact 0 6), 1), (.pos (.pair 1 2 (none : Option (Fin 14))), 1),
    (.pos (.pair 1 3 (none : Option (Fin 14))), 1), (.pos (.pair 2 6 (none : Option (Fin 14))), 1), (.pos (.pair 3 6 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 3 [4, 8, 10, 12]), 1), (.pos (.sees 0 4 [5, 9, 11, 13]), 2), (.pos (.sees 0 5 [6, 10, 11, 13]), 2),
    (.pos (.sees 2 4 [5, 9, 11, 13]), 2), (.pos (.sees 3 0 [1, 12, 13]), 1), (.pos (.sees 3 3 [4, 8, 10, 12]), 1),
    (.pos (.sees 3 5 [6, 10, 11, 13]), 1), (.pos (.sees 8 2 [3, 7, 9]), 1), (.pos (.sees 11 3 [4, 8, 10, 12]), 1),
    (.pos (.sees 13 3 [4, 8, 10, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_15763_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [141], [553], [4375], [413], [1365], [569], [], [], [], [], [], [], [5392], [10784], [11328], [10784], [12290], [5392], [11328], [648], [5392], [5392]]

/-- The masks are those of the entries. -/
theorem base3_15763_leafM_ok : base3_15763_leafM = base3_15763_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_15763_plainE : base3_15763.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_15763_inj : Function.Injective base3_15763.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_15763_ok : Leaf.okPart base3_15763 [] base3_15763_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_15763_chunk0 : Leaf.unkPartM base3_15763_leaf base3_15763_leafM (List.take 32 base3_15763_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_15763_chunk1 : Leaf.unkPartM base3_15763_leaf base3_15763_leafM (List.take 32 (List.drop 32 base3_15763_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_15763_chunk2 : Leaf.unkPartM base3_15763_leaf base3_15763_leafM (List.take 32 (List.drop 64 base3_15763_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_15763_chunk3 : Leaf.unkPartM base3_15763_leaf base3_15763_leafM (List.take 32 (List.drop 96 base3_15763_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_15763_rest : Leaf.restPart base3_15763 base3_15763_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_15763_checked : Leaf.check base3_15763 [] base3_15763_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_15763) (ok := base3_15763_leaf) (chunks := [(List.take 32 base3_15763_U), (List.take 32 (List.drop 32 base3_15763_U)), (List.take 32 (List.drop 64 base3_15763_U)), (List.take 32 (List.drop 96 base3_15763_U))]) base3_15763_ok rfl ?_ base3_15763_leafM_ok ?_ base3_15763_rest
  · rw [base3_15763_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15763_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15763_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15763_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_15763_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15764. A private group that is empty is not listed. -/
def base3_15764 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {1, 2}, {1, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 1, 4}, {0, 3, 5}],
   [7, 4, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_15764_nz : NeZero base3_15764.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_15764_U : List (Fin base3_15764.n × Fin base3_15764.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (7 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (1 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base3_15764_unknowns : base3_15764.unknownList = base3_15764_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_15764_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.floor {1, 2} [0, 2, 3, 7]), 2), (.pos (.floor {1, 3} [0, 2, 4, 8]), 1), (.pos (.floor {2, 4} [0, 3, 5, 9]), 1),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 6), 1), (.pos (.pair 1 3 (none : Option (Fin 14))), 1),
    (.pos (.pair 2 6 (none : Option (Fin 14))), 1), (.pos (.pair 3 4 (none : Option (Fin 14))), 1), (.pos (.sees 0 3 [4, 8, 10, 13]), 1),
    (.pos (.sees 0 4 [5, 9, 11, 12]), 1), (.pos (.sees 0 5 [6, 10, 11, 13]), 1), (.pos (.sees 2 0 [1, 12, 13]), 1),
    (.pos (.sees 2 4 [5, 9, 11, 12]), 1), (.pos (.sees 3 5 [6, 10, 11, 13]), 1), (.pos (.sees 12 2 [3, 7, 9]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_15764_leafM : List (List ℕ) :=
  [[], [], [], [141], [277], [553], [], [], [], [], [], [9488], [6688], [11328], [12290], [6688], [11328], [648]]

/-- The masks are those of the entries. -/
theorem base3_15764_leafM_ok : base3_15764_leafM = base3_15764_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_15764_plainE : base3_15764.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_15764_inj : Function.Injective base3_15764.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_15764_ok : Leaf.okPart base3_15764 [] base3_15764_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_15764_chunk0 : Leaf.unkPartM base3_15764_leaf base3_15764_leafM (List.take 32 base3_15764_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_15764_chunk1 : Leaf.unkPartM base3_15764_leaf base3_15764_leafM (List.take 32 (List.drop 32 base3_15764_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_15764_chunk2 : Leaf.unkPartM base3_15764_leaf base3_15764_leafM (List.take 32 (List.drop 64 base3_15764_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_15764_chunk3 : Leaf.unkPartM base3_15764_leaf base3_15764_leafM (List.take 32 (List.drop 96 base3_15764_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_15764_rest : Leaf.restPart base3_15764 base3_15764_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_15764_checked : Leaf.check base3_15764 [] base3_15764_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_15764) (ok := base3_15764_leaf) (chunks := [(List.take 32 base3_15764_U), (List.take 32 (List.drop 32 base3_15764_U)), (List.take 32 (List.drop 64 base3_15764_U)), (List.take 32 (List.drop 96 base3_15764_U))]) base3_15764_ok rfl ?_ base3_15764_leafM_ok ?_ base3_15764_rest
  · rw [base3_15764_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15764_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15764_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15764_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_15764_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15765. A private group that is empty is not listed. -/
def base3_15765 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {1, 2}, {1, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 1, 5}, {0, 3, 4}],
   [7, 4, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_15765_nz : NeZero base3_15765.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_15765_U : List (Fin base3_15765.n × Fin base3_15765.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (7 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (1 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base3_15765_unknowns : base3_15765.unknownList = base3_15765_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_15765_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 2), 2), (.pos (.cap 3), 2),
    (.pos (.floor {1, 2} [0, 2, 3, 7]), 4), (.pos (.floor {1, 3} [0, 2, 4, 8]), 2), (.pos (.floor {2, 4} [0, 3, 5, 9]), 2),
    (.pos (.contact 0 1), 4), (.pos (.contact 0 6), 2), (.pos (.pair 1 3 (none : Option (Fin 14))), 1),
    (.pos (.pair 2 5 (none : Option (Fin 14))), 2), (.pos (.pair 3 4 (none : Option (Fin 14))), 1), (.pos (.pair 3 6 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 3 [4, 8, 10, 13]), 2), (.pos (.sees 0 4 [5, 9, 11, 13]), 2), (.pos (.sees 0 5 [6, 10, 11, 12]), 2),
    (.pos (.sees 2 0 [1, 12, 13]), 2), (.pos (.sees 2 5 [6, 10, 11, 12]), 2), (.pos (.sees 3 0 [1, 12, 13]), 1),
    (.pos (.sees 3 3 [4, 8, 10, 13]), 1), (.pos (.sees 3 5 [6, 10, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_15765_leafM : List (List ℕ) :=
  [[], [], [], [141], [277], [553], [], [], [], [], [], [], [9488], [10784], [7232], [12290], [7232], [12290], [9488], [7232]]

/-- The masks are those of the entries. -/
theorem base3_15765_leafM_ok : base3_15765_leafM = base3_15765_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_15765_plainE : base3_15765.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_15765_inj : Function.Injective base3_15765.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_15765_ok : Leaf.okPart base3_15765 [] base3_15765_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_15765_chunk0 : Leaf.unkPartM base3_15765_leaf base3_15765_leafM (List.take 32 base3_15765_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_15765_chunk1 : Leaf.unkPartM base3_15765_leaf base3_15765_leafM (List.take 32 (List.drop 32 base3_15765_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_15765_chunk2 : Leaf.unkPartM base3_15765_leaf base3_15765_leafM (List.take 32 (List.drop 64 base3_15765_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_15765_chunk3 : Leaf.unkPartM base3_15765_leaf base3_15765_leafM (List.take 32 (List.drop 96 base3_15765_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_15765_rest : Leaf.restPart base3_15765 base3_15765_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_15765_checked : Leaf.check base3_15765 [] base3_15765_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_15765) (ok := base3_15765_leaf) (chunks := [(List.take 32 base3_15765_U), (List.take 32 (List.drop 32 base3_15765_U)), (List.take 32 (List.drop 64 base3_15765_U)), (List.take 32 (List.drop 96 base3_15765_U))]) base3_15765_ok rfl ?_ base3_15765_leafM_ok ?_ base3_15765_rest
  · rw [base3_15765_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15765_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15765_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15765_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_15765_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15766. A private group that is empty is not listed. -/
def base3_15766 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {1, 2}, {1, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 3, 4}, {0, 3, 5}],
   [7, 4, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_15766_nz : NeZero base3_15766.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_15766_U : List (Fin base3_15766.n × Fin base3_15766.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (7 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (1 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base3_15766_unknowns : base3_15766.unknownList = base3_15766_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_15766_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 2), 2), (.pos (.cap 3), 2),
    (.pos (.floor {1, 2} [0, 2, 3, 7]), 4), (.pos (.floor {1, 3} [0, 2, 4, 8]), 2), (.pos (.floor {2, 4} [0, 3, 5, 9]), 2),
    (.pos (.contact 0 1), 4), (.pos (.contact 0 6), 2), (.pos (.pair 1 2 (none : Option (Fin 14))), 1),
    (.pos (.pair 1 3 (none : Option (Fin 14))), 2), (.pos (.pair 2 5 (none : Option (Fin 14))), 1), (.pos (.pair 2 6 (none : Option (Fin 14))), 1),
    (.pos (.pair 3 4 (none : Option (Fin 14))), 2), (.pos (.sees 0 3 [4, 8, 10, 12, 13]), 2), (.pos (.sees 0 4 [5, 9, 11, 12]), 2),
    (.pos (.sees 0 5 [6, 10, 11, 13]), 2), (.pos (.sees 2 0 [1, 12, 13]), 1), (.pos (.sees 2 4 [5, 9, 11, 12]), 1),
    (.pos (.sees 2 5 [6, 10, 11, 13]), 1), (.pos (.sees 3 5 [6, 10, 11, 13]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_15766_leafM : List (List ℕ) :=
  [[], [], [], [141], [277], [553], [], [], [], [], [], [], [], [13584], [6688], [11328], [12290], [6688], [11328], [11328]]

/-- The masks are those of the entries. -/
theorem base3_15766_leafM_ok : base3_15766_leafM = base3_15766_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_15766_plainE : base3_15766.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_15766_inj : Function.Injective base3_15766.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_15766_ok : Leaf.okPart base3_15766 [] base3_15766_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_15766_chunk0 : Leaf.unkPartM base3_15766_leaf base3_15766_leafM (List.take 32 base3_15766_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_15766_chunk1 : Leaf.unkPartM base3_15766_leaf base3_15766_leafM (List.take 32 (List.drop 32 base3_15766_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_15766_chunk2 : Leaf.unkPartM base3_15766_leaf base3_15766_leafM (List.take 32 (List.drop 64 base3_15766_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_15766_chunk3 : Leaf.unkPartM base3_15766_leaf base3_15766_leafM (List.take 32 (List.drop 96 base3_15766_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_15766_rest : Leaf.restPart base3_15766 base3_15766_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_15766_checked : Leaf.check base3_15766 [] base3_15766_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_15766) (ok := base3_15766_leaf) (chunks := [(List.take 32 base3_15766_U), (List.take 32 (List.drop 32 base3_15766_U)), (List.take 32 (List.drop 64 base3_15766_U)), (List.take 32 (List.drop 96 base3_15766_U))]) base3_15766_ok rfl ?_ base3_15766_leafM_ok ?_ base3_15766_rest
  · rw [base3_15766_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15766_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15766_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15766_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_15766_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15767. A private group that is empty is not listed. -/
def base3_15767 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {1, 2}, {1, 3}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 4}, {0, 2, 5}],
   [7, 4, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_15767_nz : NeZero base3_15767.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_15767_U : List (Fin base3_15767.n × Fin base3_15767.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (7 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (1 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base3_15767_unknowns : base3_15767.unknownList = base3_15767_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_15767_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 10), (.pos (.cap 1), 1), (.pos (.cap 2), 4),
    (.pos (.cap 3), 3), (.pos (.cap 4), 3), (.pos (.cap 5), 2),
    (.pos (.cap 6), 2), (.pos (.floor {1, 2} [0, 2, 3, 7]), 3), (.pos (.floor {4, 5} [0, 5, 6, 11]), 1),
    (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 12]), 2), (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 13]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 7, 8]), 3),
    (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 8, 9]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 8, 10]), 2), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 11]), 1),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 9]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 9, 10, 11]), 2), (.pos (.floor {0, 1, 2, 5} [0, 1, 2, 3, 6, 7, 13]), 1),
    (.pos (.floor {0, 1, 3, 4} [0, 1, 2, 4, 5, 8, 9, 12]), 1), (.pos (.floor {0, 2, 3, 5} [0, 1, 3, 4, 6, 10, 13]), 1), (.pos (.contact 0 1), 5),
    (.pos (.pair 3 4 (none : Option (Fin 14))), 1), (.pos (.sees 0 2 [3, 7, 13]), 3), (.pos (.sees 0 3 [4, 8, 9, 10]), 2),
    (.pos (.sees 0 4 [5, 9, 11, 12]), 3), (.pos (.sees 0 5 [6, 10, 11, 13]), 3), (.pos (.sees 2 0 [1, 12, 13]), 1),
    (.pos (.sees 2 4 [5, 9, 11, 12]), 1), (.pos (.sees 2 5 [6, 10, 11, 13]), 2), (.pos (.sees 3 0 [1, 12, 13]), 1),
    (.pos (.sees 3 4 [5, 9, 11, 12]), 2), (.pos (.sees 3 5 [6, 10, 11, 13]), 1), (.pos (.sees 4 0 [1, 12, 13]), 2),
    (.pos (.sees 5 2 [3, 7, 13]), 2), (.pos (.sees 6 2 [3, 7, 13]), 1), (.pos (.sees 11 0 [1, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_15767_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [141], [2145], [4135], [8267], [413], [821], [1365], [2149], [569], [3697], [8399], [4919], [9307], [], [], [8328], [1808], [6688], [11328], [12290], [6688], [11328], [12290], [6688], [11328], [12290], [8328], [8328], [12290]]

/-- The masks are those of the entries. -/
theorem base3_15767_leafM_ok : base3_15767_leafM = base3_15767_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_15767_plainE : base3_15767.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_15767_inj : Function.Injective base3_15767.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_15767_ok : Leaf.okPart base3_15767 [] base3_15767_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_15767_chunk0 : Leaf.unkPartM base3_15767_leaf base3_15767_leafM (List.take 32 base3_15767_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_15767_chunk1 : Leaf.unkPartM base3_15767_leaf base3_15767_leafM (List.take 32 (List.drop 32 base3_15767_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_15767_chunk2 : Leaf.unkPartM base3_15767_leaf base3_15767_leafM (List.take 32 (List.drop 64 base3_15767_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_15767_chunk3 : Leaf.unkPartM base3_15767_leaf base3_15767_leafM (List.take 32 (List.drop 96 base3_15767_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_15767_rest : Leaf.restPart base3_15767 base3_15767_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_15767_checked : Leaf.check base3_15767 [] base3_15767_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_15767) (ok := base3_15767_leaf) (chunks := [(List.take 32 base3_15767_U), (List.take 32 (List.drop 32 base3_15767_U)), (List.take 32 (List.drop 64 base3_15767_U)), (List.take 32 (List.drop 96 base3_15767_U))]) base3_15767_ok rfl ?_ base3_15767_leafM_ok ?_ base3_15767_rest
  · rw [base3_15767_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15767_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15767_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15767_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_15767_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15768. A private group that is empty is not listed. -/
def base3_15768 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {1, 2}, {1, 3}, {3, 4}, {3, 5}, {4, 5}, {0, 2, 3}, {0, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_15768_nz : NeZero base3_15768.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_15768_U : List (Fin base3_15768.n × Fin base3_15768.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (7 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (1 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base3_15768_unknowns : base3_15768.unknownList = base3_15768_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_15768_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 2), (.pos (.cap 4), 1),
    (.pos (.cap 8), 1), (.pos (.floor {1, 2} [0, 2, 3, 7]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 7, 8]), 1),
    (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 8, 9]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 8, 10]), 1), (.pos (.contact 0 1), 2),
    (.pos (.pair 1 2 (none : Option (Fin 14))), 2), (.pos (.sees 0 4 [5, 9, 11, 13]), 1), (.pos (.sees 0 5 [6, 10, 11, 13]), 1),
    (.pos (.sees 2 4 [5, 9, 11, 13]), 1), (.pos (.sees 2 5 [6, 10, 11, 13]), 1), (.pos (.sees 4 0 [1, 12, 13]), 1),
    (.pos (.sees 8 0 [1, 12, 13]), 1), (.pos (.sees 12 1 [2, 7, 8]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_15768_leafM : List (List ℕ) :=
  [[], [], [], [], [141], [413], [821], [1365], [], [], [10784], [11328], [10784], [11328], [12290], [12290], [388]]

/-- The masks are those of the entries. -/
theorem base3_15768_leafM_ok : base3_15768_leafM = base3_15768_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_15768_plainE : base3_15768.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_15768_inj : Function.Injective base3_15768.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_15768_ok : Leaf.okPart base3_15768 [] base3_15768_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_15768_chunk0 : Leaf.unkPartM base3_15768_leaf base3_15768_leafM (List.take 32 base3_15768_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_15768_chunk1 : Leaf.unkPartM base3_15768_leaf base3_15768_leafM (List.take 32 (List.drop 32 base3_15768_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_15768_chunk2 : Leaf.unkPartM base3_15768_leaf base3_15768_leafM (List.take 32 (List.drop 64 base3_15768_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_15768_chunk3 : Leaf.unkPartM base3_15768_leaf base3_15768_leafM (List.take 32 (List.drop 96 base3_15768_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_15768_rest : Leaf.restPart base3_15768 base3_15768_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_15768_checked : Leaf.check base3_15768 [] base3_15768_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_15768) (ok := base3_15768_leaf) (chunks := [(List.take 32 base3_15768_U), (List.take 32 (List.drop 32 base3_15768_U)), (List.take 32 (List.drop 64 base3_15768_U)), (List.take 32 (List.drop 96 base3_15768_U))]) base3_15768_ok rfl ?_ base3_15768_leafM_ok ?_ base3_15768_rest
  · rw [base3_15768_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15768_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15768_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15768_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_15768_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15769. A private group that is empty is not listed. -/
def base3_15769 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {1, 2}, {1, 3}, {3, 4}, {3, 5}, {4, 5}, {0, 2, 4}, {0, 2, 5}],
   [7, 4, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_15769_nz : NeZero base3_15769.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_15769_U : List (Fin base3_15769.n × Fin base3_15769.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (7 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (1 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base3_15769_unknowns : base3_15769.unknownList = base3_15769_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_15769_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 2), (.pos (.cap 4), 1),
    (.pos (.cap 8), 1), (.pos (.floor {1, 2} [0, 2, 3, 7]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 7, 8]), 1),
    (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 8, 9]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 8, 10]), 1), (.pos (.contact 0 1), 2),
    (.pos (.pair 1 2 (none : Option (Fin 14))), 2), (.pos (.sees 0 4 [5, 9, 11, 12]), 1), (.pos (.sees 0 5 [6, 10, 11, 13]), 1),
    (.pos (.sees 2 4 [5, 9, 11, 12]), 1), (.pos (.sees 2 5 [6, 10, 11, 13]), 1), (.pos (.sees 4 0 [1, 12, 13]), 1),
    (.pos (.sees 11 3 [4, 8, 9, 10]), 1), (.pos (.sees 12 1 [2, 7, 8]), 1), (.pos (.sees 13 1 [2, 7, 8]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_15769_leafM : List (List ℕ) :=
  [[], [], [], [], [141], [413], [821], [1365], [], [], [6688], [11328], [6688], [11328], [12290], [1808], [388], [388]]

/-- The masks are those of the entries. -/
theorem base3_15769_leafM_ok : base3_15769_leafM = base3_15769_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_15769_plainE : base3_15769.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_15769_inj : Function.Injective base3_15769.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_15769_ok : Leaf.okPart base3_15769 [] base3_15769_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_15769_chunk0 : Leaf.unkPartM base3_15769_leaf base3_15769_leafM (List.take 32 base3_15769_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_15769_chunk1 : Leaf.unkPartM base3_15769_leaf base3_15769_leafM (List.take 32 (List.drop 32 base3_15769_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_15769_chunk2 : Leaf.unkPartM base3_15769_leaf base3_15769_leafM (List.take 32 (List.drop 64 base3_15769_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_15769_chunk3 : Leaf.unkPartM base3_15769_leaf base3_15769_leafM (List.take 32 (List.drop 96 base3_15769_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_15769_rest : Leaf.restPart base3_15769 base3_15769_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_15769_checked : Leaf.check base3_15769 [] base3_15769_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_15769) (ok := base3_15769_leaf) (chunks := [(List.take 32 base3_15769_U), (List.take 32 (List.drop 32 base3_15769_U)), (List.take 32 (List.drop 64 base3_15769_U)), (List.take 32 (List.drop 96 base3_15769_U))]) base3_15769_ok rfl ?_ base3_15769_leafM_ok ?_ base3_15769_rest
  · rw [base3_15769_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15769_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15769_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15769_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_15769_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15770. A private group that is empty is not listed. -/
def base3_15770 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {1, 2}, {1, 3}, {3, 4}, {3, 5}, {4, 5}, {0, 2, 4}, {0, 3, 5}],
   [7, 4, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_15770_nz : NeZero base3_15770.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_15770_U : List (Fin base3_15770.n × Fin base3_15770.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (7 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (1 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base3_15770_unknowns : base3_15770.unknownList = base3_15770_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_15770_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 2), (.pos (.cap 4), 1),
    (.pos (.cap 8), 1), (.pos (.floor {1, 2} [0, 2, 3, 7]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 7, 8]), 1),
    (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 8, 9]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 8, 10]), 1), (.pos (.contact 0 1), 2),
    (.pos (.pair 1 2 (none : Option (Fin 14))), 1), (.pos (.sees 0 4 [5, 9, 11, 12]), 1), (.pos (.sees 0 5 [6, 10, 11, 13]), 1),
    (.pos (.sees 2 0 [1, 12, 13]), 1), (.pos (.sees 2 4 [5, 9, 11, 12]), 1), (.pos (.sees 2 5 [6, 10, 11, 13]), 1),
    (.pos (.sees 4 0 [1, 12, 13]), 1), (.pos (.sees 8 0 [1, 12, 13]), 1), (.pos (.sees 11 3 [4, 8, 9, 10, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_15770_leafM : List (List ℕ) :=
  [[], [], [], [], [141], [413], [821], [1365], [], [], [6688], [11328], [12290], [6688], [11328], [12290], [12290], [10000]]

/-- The masks are those of the entries. -/
theorem base3_15770_leafM_ok : base3_15770_leafM = base3_15770_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_15770_plainE : base3_15770.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_15770_inj : Function.Injective base3_15770.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_15770_ok : Leaf.okPart base3_15770 [] base3_15770_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_15770_chunk0 : Leaf.unkPartM base3_15770_leaf base3_15770_leafM (List.take 32 base3_15770_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_15770_chunk1 : Leaf.unkPartM base3_15770_leaf base3_15770_leafM (List.take 32 (List.drop 32 base3_15770_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_15770_chunk2 : Leaf.unkPartM base3_15770_leaf base3_15770_leafM (List.take 32 (List.drop 64 base3_15770_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_15770_chunk3 : Leaf.unkPartM base3_15770_leaf base3_15770_leafM (List.take 32 (List.drop 96 base3_15770_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_15770_rest : Leaf.restPart base3_15770 base3_15770_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_15770_checked : Leaf.check base3_15770 [] base3_15770_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_15770) (ok := base3_15770_leaf) (chunks := [(List.take 32 base3_15770_U), (List.take 32 (List.drop 32 base3_15770_U)), (List.take 32 (List.drop 64 base3_15770_U)), (List.take 32 (List.drop 96 base3_15770_U))]) base3_15770_ok rfl ?_ base3_15770_leafM_ok ?_ base3_15770_rest
  · rw [base3_15770_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15770_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15770_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15770_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_15770_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15771. A private group that is empty is not listed. -/
def base3_15771 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {1, 2}, {1, 3}, {3, 4}, {3, 5}, {4, 5}, {0, 2, 4}, {0, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_15771_nz : NeZero base3_15771.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_15771_U : List (Fin base3_15771.n × Fin base3_15771.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (7 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (1 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base3_15771_unknowns : base3_15771.unknownList = base3_15771_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_15771_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 15), (.pos (.cap 2), 10), (.pos (.cap 3), 1),
    (.pos (.cap 4), 6), (.pos (.cap 5), 2), (.pos (.cap 6), 2),
    (.pos (.cap 8), 3), (.pos (.cap 11), 1), (.pos (.floor {1, 2} [0, 2, 3, 7]), 7),
    (.pos (.floor {3, 4} [0, 4, 5, 9]), 1), (.pos (.floor {3, 5} [0, 4, 6, 10]), 1), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 8]), 3),
    (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 7, 8]), 3), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 7]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 8, 9]), 5),
    (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 8, 10]), 5), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 11]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 9, 10, 11]), 2),
    (.pos (.floor {0, 2, 4, 5} [0, 1, 3, 5, 6, 11, 12, 13]), 1), (.pos (.contact 0 1), 11), (.pos (.contact 0 5), 1),
    (.pos (.pair 1 2 (none : Option (Fin 14))), 7), (.pos (.pair 1 6 (none : Option (Fin 14))), 1), (.pos (.pair 2 5 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 2 [3, 7, 12]), 4), (.pos (.sees 0 3 [4, 8, 9, 10]), 1), (.pos (.sees 0 4 [5, 9, 11, 12, 13]), 6),
    (.pos (.sees 0 5 [6, 10, 11, 13]), 6), (.pos (.sees 2 4 [5, 9, 11, 12, 13]), 5), (.pos (.sees 2 5 [6, 10, 11, 13]), 5),
    (.pos (.sees 3 3 [4, 8, 9, 10]), 1), (.pos (.sees 4 0 [1, 12, 13]), 3), (.pos (.sees 4 2 [3, 7, 12]), 3),
    (.pos (.sees 5 0 [1, 12, 13]), 1), (.pos (.sees 5 2 [3, 7, 12]), 2), (.pos (.sees 6 2 [3, 7, 12]), 1),
    (.pos (.sees 11 2 [3, 7, 12]), 1), (.pos (.sees 11 3 [4, 8, 9, 10]), 4), (.pos (.sees 12 1 [2, 7, 8]), 3),
    (.pos (.sees 13 3 [4, 8, 9, 10]), 3)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_15771_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [141], [561], [1105], [279], [413], [205], [821], [1365], [2149], [3697], [14443], [], [], [], [], [], [4232], [1808], [14880], [11328], [14880], [11328], [1808], [12290], [4232], [12290], [4232], [4232], [4232], [1808], [388], [1808]]

/-- The masks are those of the entries. -/
theorem base3_15771_leafM_ok : base3_15771_leafM = base3_15771_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_15771_plainE : base3_15771.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_15771_inj : Function.Injective base3_15771.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_15771_ok : Leaf.okPart base3_15771 [] base3_15771_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_15771_chunk0 : Leaf.unkPartM base3_15771_leaf base3_15771_leafM (List.take 32 base3_15771_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_15771_chunk1 : Leaf.unkPartM base3_15771_leaf base3_15771_leafM (List.take 32 (List.drop 32 base3_15771_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_15771_chunk2 : Leaf.unkPartM base3_15771_leaf base3_15771_leafM (List.take 32 (List.drop 64 base3_15771_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_15771_chunk3 : Leaf.unkPartM base3_15771_leaf base3_15771_leafM (List.take 32 (List.drop 96 base3_15771_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_15771_rest : Leaf.restPart base3_15771 base3_15771_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_15771_checked : Leaf.check base3_15771 [] base3_15771_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_15771) (ok := base3_15771_leaf) (chunks := [(List.take 32 base3_15771_U), (List.take 32 (List.drop 32 base3_15771_U)), (List.take 32 (List.drop 64 base3_15771_U)), (List.take 32 (List.drop 96 base3_15771_U))]) base3_15771_ok rfl ?_ base3_15771_leafM_ok ?_ base3_15771_rest
  · rw [base3_15771_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15771_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15771_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15771_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_15771_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15772. A private group that is empty is not listed. -/
def base3_15772 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {1, 2}, {1, 3}, {3, 4}, {4, 5}, {0, 1, 2}, {0, 3, 5}],
   [7, 4, 3, 3, 3, 3, 3, 2, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_15772_nz : NeZero base3_15772.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_15772_U : List (Fin base3_15772.n × Fin base3_15772.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (7 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (1 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (6 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (7 : Fin 13))]

theorem base3_15772_unknowns : base3_15772.unknownList = base3_15772_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_15772_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 2), 2), (.pos (.cap 5), 2),
    (.pos (.floor {1, 2} [0, 2, 3, 7]), 2), (.pos (.floor {4, 5} [0, 5, 6, 10]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 8, 9]), 2),
    (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 10]), 1), (.pos (.contact 0 1), 3), (.pos (.contact 0 5), 1),
    (.pos (.pair 1 2 (none : Option (Fin 13))), 1), (.pos (.pair 1 5 (none : Option (Fin 13))), 2), (.pos (.pair 2 5 (none : Option (Fin 13))), 1),
    (.pos (.sees 0 2 [3, 7, 11]), 1), (.pos (.sees 0 3 [4, 8, 9, 12]), 1), (.pos (.sees 0 5 [6, 10, 12]), 1),
    (.pos (.sees 2 0 [1, 11, 12]), 1), (.pos (.sees 2 5 [6, 10, 12]), 1), (.pos (.sees 5 2 [3, 7, 11]), 2),
    (.pos (.sees 12 4 [5, 9, 10]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_15772_leafM : List (List ℕ) :=
  [[], [], [], [141], [1121], [821], [1125], [], [], [], [], [], [2184], [4880], [5184], [6146], [5184], [2184], [1568]]

/-- The masks are those of the entries. -/
theorem base3_15772_leafM_ok : base3_15772_leafM = base3_15772_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_15772_plainE : base3_15772.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_15772_inj : Function.Injective base3_15772.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_15772_ok : Leaf.okPart base3_15772 [] base3_15772_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_15772_chunk0 : Leaf.unkPartM base3_15772_leaf base3_15772_leafM (List.take 32 base3_15772_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_15772_chunk1 : Leaf.unkPartM base3_15772_leaf base3_15772_leafM (List.take 32 (List.drop 32 base3_15772_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_15772_chunk2 : Leaf.unkPartM base3_15772_leaf base3_15772_leafM (List.take 32 (List.drop 64 base3_15772_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_15772_chunk3 : Leaf.unkPartM base3_15772_leaf base3_15772_leafM (List.take 32 (List.drop 96 base3_15772_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_15772_rest : Leaf.restPart base3_15772 base3_15772_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_15772_checked : Leaf.check base3_15772 [] base3_15772_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_15772) (ok := base3_15772_leaf) (chunks := [(List.take 32 base3_15772_U), (List.take 32 (List.drop 32 base3_15772_U)), (List.take 32 (List.drop 64 base3_15772_U)), (List.take 32 (List.drop 96 base3_15772_U))]) base3_15772_ok rfl ?_ base3_15772_leafM_ok ?_ base3_15772_rest
  · rw [base3_15772_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15772_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15772_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15772_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_15772_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15773. A private group that is empty is not listed. -/
def base3_15773 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {1, 2}, {1, 3}, {3, 4}, {4, 5}, {0, 1, 3}, {0, 2, 5}],
   [7, 4, 3, 3, 3, 3, 3, 2, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_15773_nz : NeZero base3_15773.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_15773_U : List (Fin base3_15773.n × Fin base3_15773.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (7 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (1 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (6 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (9 : Fin 13))]

theorem base3_15773_unknowns : base3_15773.unknownList = base3_15773_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_15773_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 1), (.pos (.cap 5), 1),
    (.pos (.floor {1, 2} [0, 2, 3, 7]), 1), (.pos (.floor {4, 5} [0, 5, 6, 10]), 1), (.pos (.floor {0, 1, 4} [0, 1, 2, 5]), 1),
    (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 8, 9]), 1), (.pos (.contact 0 1), 1), (.pos (.sees 0 2 [3, 7, 12]), 1),
    (.pos (.sees 0 3 [4, 8, 9, 11]), 1), (.pos (.sees 0 5 [6, 10, 12]), 1), (.pos (.sees 2 5 [6, 10, 12]), 1),
    (.pos (.sees 5 2 [3, 7, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_15773_leafM : List (List ℕ) :=
  [[], [], [], [141], [1121], [39], [821], [], [4232], [2832], [5184], [5184], [4232]]

/-- The masks are those of the entries. -/
theorem base3_15773_leafM_ok : base3_15773_leafM = base3_15773_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_15773_plainE : base3_15773.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_15773_inj : Function.Injective base3_15773.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_15773_ok : Leaf.okPart base3_15773 [] base3_15773_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_15773_chunk0 : Leaf.unkPartM base3_15773_leaf base3_15773_leafM (List.take 32 base3_15773_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_15773_chunk1 : Leaf.unkPartM base3_15773_leaf base3_15773_leafM (List.take 32 (List.drop 32 base3_15773_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_15773_chunk2 : Leaf.unkPartM base3_15773_leaf base3_15773_leafM (List.take 32 (List.drop 64 base3_15773_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_15773_chunk3 : Leaf.unkPartM base3_15773_leaf base3_15773_leafM (List.take 32 (List.drop 96 base3_15773_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_15773_rest : Leaf.restPart base3_15773 base3_15773_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_15773_checked : Leaf.check base3_15773 [] base3_15773_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_15773) (ok := base3_15773_leaf) (chunks := [(List.take 32 base3_15773_U), (List.take 32 (List.drop 32 base3_15773_U)), (List.take 32 (List.drop 64 base3_15773_U)), (List.take 32 (List.drop 96 base3_15773_U))]) base3_15773_ok rfl ?_ base3_15773_leafM_ok ?_ base3_15773_rest
  · rw [base3_15773_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15773_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15773_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15773_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_15773_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15774. A private group that is empty is not listed. -/
def base3_15774 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {1, 2}, {1, 3}, {3, 4}, {4, 5}, {0, 1, 5}, {0, 2, 3}],
   [7, 4, 3, 3, 3, 3, 3, 2, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_15774_nz : NeZero base3_15774.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_15774_U : List (Fin base3_15774.n × Fin base3_15774.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (7 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (1 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (12 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (6 : Fin 13)), ((12 : Fin 13), (10 : Fin 13))]

theorem base3_15774_unknowns : base3_15774.unknownList = base3_15774_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_15774_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 2), 2), (.pos (.cap 5), 2),
    (.pos (.floor {1, 2} [0, 2, 3, 7]), 1), (.pos (.floor {4, 5} [0, 5, 6, 10]), 2), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 7]), 1),
    (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 8, 9]), 2), (.pos (.contact 0 1), 3), (.pos (.contact 0 2), 1),
    (.pos (.pair 1 5 (none : Option (Fin 13))), 1), (.pos (.pair 2 5 (none : Option (Fin 13))), 1), (.pos (.sees 0 2 [3, 7, 12]), 1),
    (.pos (.sees 0 3 [4, 8, 9, 12]), 1), (.pos (.sees 0 5 [6, 10, 11]), 1), (.pos (.sees 2 0 [1, 11, 12]), 2),
    (.pos (.sees 2 5 [6, 10, 11]), 2), (.pos (.sees 5 0 [1, 11, 12]), 1), (.pos (.sees 5 2 [3, 7, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_15774_leafM : List (List ℕ) :=
  [[], [], [], [141], [1121], [173], [821], [], [], [], [], [4232], [4880], [3136], [6146], [3136], [6146], [4232]]

/-- The masks are those of the entries. -/
theorem base3_15774_leafM_ok : base3_15774_leafM = base3_15774_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_15774_plainE : base3_15774.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_15774_inj : Function.Injective base3_15774.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_15774_ok : Leaf.okPart base3_15774 [] base3_15774_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_15774_chunk0 : Leaf.unkPartM base3_15774_leaf base3_15774_leafM (List.take 32 base3_15774_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_15774_chunk1 : Leaf.unkPartM base3_15774_leaf base3_15774_leafM (List.take 32 (List.drop 32 base3_15774_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_15774_chunk2 : Leaf.unkPartM base3_15774_leaf base3_15774_leafM (List.take 32 (List.drop 64 base3_15774_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_15774_chunk3 : Leaf.unkPartM base3_15774_leaf base3_15774_leafM (List.take 32 (List.drop 96 base3_15774_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_15774_rest : Leaf.restPart base3_15774 base3_15774_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_15774_checked : Leaf.check base3_15774 [] base3_15774_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_15774) (ok := base3_15774_leaf) (chunks := [(List.take 32 base3_15774_U), (List.take 32 (List.drop 32 base3_15774_U)), (List.take 32 (List.drop 64 base3_15774_U)), (List.take 32 (List.drop 96 base3_15774_U))]) base3_15774_ok rfl ?_ base3_15774_leafM_ok ?_ base3_15774_rest
  · rw [base3_15774_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15774_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15774_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15774_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_15774_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15775. A private group that is empty is not listed. -/
def base3_15775 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {1, 2}, {1, 3}, {3, 4}, {4, 5}, {0, 2, 3}, {0, 2, 5}],
   [7, 4, 3, 3, 3, 3, 3, 2, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_15775_nz : NeZero base3_15775.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_15775_U : List (Fin base3_15775.n × Fin base3_15775.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (7 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (1 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (6 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (9 : Fin 13))]

theorem base3_15775_unknowns : base3_15775.unknownList = base3_15775_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_15775_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 2), 2), (.pos (.cap 5), 2),
    (.pos (.floor {1, 2} [0, 2, 3, 7]), 1), (.pos (.floor {4, 5} [0, 5, 6, 10]), 2), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 7]), 1),
    (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 8, 9]), 2), (.pos (.contact 0 1), 3), (.pos (.contact 0 2), 1),
    (.pos (.pair 1 2 (none : Option (Fin 13))), 2), (.pos (.pair 1 5 (none : Option (Fin 13))), 1), (.pos (.pair 2 5 (none : Option (Fin 13))), 1),
    (.pos (.sees 0 2 [3, 7, 11, 12]), 1), (.pos (.sees 0 3 [4, 8, 9, 11]), 1), (.pos (.sees 0 5 [6, 10, 12]), 1),
    (.pos (.sees 2 5 [6, 10, 12]), 2), (.pos (.sees 5 0 [1, 11, 12]), 1), (.pos (.sees 5 2 [3, 7, 11, 12]), 1),
    (.pos (.sees 11 1 [2, 7, 8]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_15775_leafM : List (List ℕ) :=
  [[], [], [], [141], [1121], [173], [821], [], [], [], [], [], [6280], [2832], [5184], [5184], [6146], [6280], [388]]

/-- The masks are those of the entries. -/
theorem base3_15775_leafM_ok : base3_15775_leafM = base3_15775_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_15775_plainE : base3_15775.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_15775_inj : Function.Injective base3_15775.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_15775_ok : Leaf.okPart base3_15775 [] base3_15775_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_15775_chunk0 : Leaf.unkPartM base3_15775_leaf base3_15775_leafM (List.take 32 base3_15775_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_15775_chunk1 : Leaf.unkPartM base3_15775_leaf base3_15775_leafM (List.take 32 (List.drop 32 base3_15775_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_15775_chunk2 : Leaf.unkPartM base3_15775_leaf base3_15775_leafM (List.take 32 (List.drop 64 base3_15775_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_15775_chunk3 : Leaf.unkPartM base3_15775_leaf base3_15775_leafM (List.take 32 (List.drop 96 base3_15775_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_15775_rest : Leaf.restPart base3_15775 base3_15775_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_15775_checked : Leaf.check base3_15775 [] base3_15775_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_15775) (ok := base3_15775_leaf) (chunks := [(List.take 32 base3_15775_U), (List.take 32 (List.drop 32 base3_15775_U)), (List.take 32 (List.drop 64 base3_15775_U)), (List.take 32 (List.drop 96 base3_15775_U))]) base3_15775_ok rfl ?_ base3_15775_leafM_ok ?_ base3_15775_rest
  · rw [base3_15775_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15775_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15775_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15775_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_15775_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15776. A private group that is empty is not listed. -/
def base3_15776 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {1, 2}, {1, 3}, {3, 4}, {4, 5}, {0, 2, 3}, {0, 3, 5}],
   [7, 4, 3, 3, 3, 3, 3, 2, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_15776_nz : NeZero base3_15776.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_15776_U : List (Fin base3_15776.n × Fin base3_15776.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (7 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (1 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (6 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (7 : Fin 13))]

theorem base3_15776_unknowns : base3_15776.unknownList = base3_15776_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_15776_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 2), 2), (.pos (.cap 5), 2),
    (.pos (.floor {1, 2} [0, 2, 3, 7]), 2), (.pos (.floor {4, 5} [0, 5, 6, 10]), 2), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 8, 9]), 2),
    (.pos (.contact 0 1), 3), (.pos (.contact 0 2), 1), (.pos (.contact 0 5), 1),
    (.pos (.pair 1 2 (none : Option (Fin 13))), 2), (.pos (.pair 1 5 (none : Option (Fin 13))), 2), (.pos (.pair 2 5 (none : Option (Fin 13))), 2),
    (.pos (.sees 0 2 [3, 7, 11]), 1), (.pos (.sees 0 3 [4, 8, 9, 11, 12]), 1), (.pos (.sees 0 5 [6, 10, 12]), 1),
    (.pos (.sees 2 5 [6, 10, 12]), 2), (.pos (.sees 5 2 [3, 7, 11]), 2), (.pos (.sees 11 1 [2, 7, 8]), 2),
    (.pos (.sees 12 4 [5, 9, 10]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_15776_leafM : List (List ℕ) :=
  [[], [], [], [141], [1121], [821], [], [], [], [], [], [], [2184], [6928], [5184], [5184], [2184], [388], [1568]]

/-- The masks are those of the entries. -/
theorem base3_15776_leafM_ok : base3_15776_leafM = base3_15776_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_15776_plainE : base3_15776.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_15776_inj : Function.Injective base3_15776.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_15776_ok : Leaf.okPart base3_15776 [] base3_15776_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_15776_chunk0 : Leaf.unkPartM base3_15776_leaf base3_15776_leafM (List.take 32 base3_15776_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_15776_chunk1 : Leaf.unkPartM base3_15776_leaf base3_15776_leafM (List.take 32 (List.drop 32 base3_15776_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_15776_chunk2 : Leaf.unkPartM base3_15776_leaf base3_15776_leafM (List.take 32 (List.drop 64 base3_15776_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_15776_chunk3 : Leaf.unkPartM base3_15776_leaf base3_15776_leafM (List.take 32 (List.drop 96 base3_15776_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_15776_rest : Leaf.restPart base3_15776 base3_15776_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_15776_checked : Leaf.check base3_15776 [] base3_15776_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_15776) (ok := base3_15776_leaf) (chunks := [(List.take 32 base3_15776_U), (List.take 32 (List.drop 32 base3_15776_U)), (List.take 32 (List.drop 64 base3_15776_U)), (List.take 32 (List.drop 96 base3_15776_U))]) base3_15776_ok rfl ?_ base3_15776_leafM_ok ?_ base3_15776_rest
  · rw [base3_15776_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15776_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15776_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15776_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_15776_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15777. A private group that is empty is not listed. -/
def base3_15777 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {1, 2}, {1, 3}, {1, 4}, {1, 5}, {2, 3}, {4, 5}, {0, 2, 4}, {0, 3, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_15777_nz : NeZero base3_15777.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_15777_U : List (Fin base3_15777.n × Fin base3_15777.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (7 : Fin 15)), ((1 : Fin 15), (8 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (14 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (1 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (1 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((11 : Fin 15), (12 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (11 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (6 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (5 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (9 : Fin 15))]

theorem base3_15777_unknowns : base3_15777.unknownList = base3_15777_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_15777_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 3), 1), (.pos (.cap 4), 1), (.pos (.cap 5), 1),
    (.pos (.cap 6), 1), (.pos (.floor {2, 3} [0, 3, 4, 11]), 1), (.pos (.floor {4, 5} [0, 5, 6, 12]), 1),
    (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 13]), 1), (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 14]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 7, 8, 11]), 1),
    (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 9, 10, 12]), 1), (.pos (.floor {0, 1, 2, 4} [0, 1, 2, 3, 5, 7, 9, 13]), 1), (.pos (.floor {0, 1, 3, 5} [0, 1, 2, 4, 6, 8, 10, 14]), 1),
    (.pos (.contact 0 1), 1), (.pos (.sees 0 1 [2, 7, 8, 9, 10]), 1), (.pos (.sees 0 2 [3, 7, 11, 13]), 1),
    (.pos (.sees 0 3 [4, 8, 11, 14]), 1), (.pos (.sees 0 4 [5, 9, 12, 13]), 1), (.pos (.sees 0 5 [6, 10, 12, 14]), 1),
    (.pos (.sees 3 5 [6, 10, 12, 14]), 1), (.pos (.sees 4 4 [5, 9, 12, 13]), 1), (.pos (.sees 5 3 [4, 8, 11, 14]), 1),
    (.pos (.sees 6 2 [3, 7, 11, 13]), 1), (.pos (.sees 11 0 [1, 13, 14]), 1), (.pos (.sees 12 0 [1, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_15777_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [2073], [4193], [8235], [16467], [2461], [5733], [8879], [17751], [], [1924], [10376], [18704], [12832], [21568], [21568], [12832], [18704], [10376], [24578], [24578]]

/-- The masks are those of the entries. -/
theorem base3_15777_leafM_ok : base3_15777_leafM = base3_15777_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_15777_plainE : base3_15777.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_15777_inj : Function.Injective base3_15777.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_15777_ok : Leaf.okPart base3_15777 [] base3_15777_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_15777_chunk0 : Leaf.unkPartM base3_15777_leaf base3_15777_leafM (List.take 32 base3_15777_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_15777_chunk1 : Leaf.unkPartM base3_15777_leaf base3_15777_leafM (List.take 32 (List.drop 32 base3_15777_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_15777_chunk2 : Leaf.unkPartM base3_15777_leaf base3_15777_leafM (List.take 32 (List.drop 64 base3_15777_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_15777_chunk3 : Leaf.unkPartM base3_15777_leaf base3_15777_leafM (List.take 32 (List.drop 96 base3_15777_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_15777_chunk4 : Leaf.unkPartM base3_15777_leaf base3_15777_leafM (List.take 32 (List.drop 128 base3_15777_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_15777_rest : Leaf.restPart base3_15777 base3_15777_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_15777_checked : Leaf.check base3_15777 [] base3_15777_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_15777) (ok := base3_15777_leaf) (chunks := [(List.take 32 base3_15777_U), (List.take 32 (List.drop 32 base3_15777_U)), (List.take 32 (List.drop 64 base3_15777_U)), (List.take 32 (List.drop 96 base3_15777_U)), (List.take 32 (List.drop 128 base3_15777_U))]) base3_15777_ok rfl ?_ base3_15777_leafM_ok ?_ base3_15777_rest
  · rw [base3_15777_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15777_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15777_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15777_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15777_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_15777_chunk4

end Erdos151
