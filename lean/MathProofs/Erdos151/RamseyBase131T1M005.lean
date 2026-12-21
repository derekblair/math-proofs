import MathProofs.Erdos151.RamseyClassFast

/-! Representatives 100 to 119 of the count triple (8, 17, 36) at 131 edges.
Every representative is a configuration with one leaf whose certificate the kernel
checks in parts: the entries, the unknowns in chunks (by the values of their positions and
the bit masks of their lists), and the remaining conditions. The unknowns are listed once;
the chunks are cuts of that list. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
representative 100. A private group that is empty is not listed. -/
def base1_0100 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 4}, {2, 3}, {2, 5}, {3, 5}, {4, 5}, {2, 3, 4}],
   [8, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0100_nz : NeZero base1_0100.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0100_U : List (Fin base1_0100.n × Fin base1_0100.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base1_0100_unknowns : base1_0100.unknownList = base1_0100_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0100_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.total), 7), (.pos (.cap 0), 34), (.pos (.cap 1), 7),
    (.pos (.cap 2), 27), (.pos (.cap 3), 9), (.pos (.cap 4), 9),
    (.pos (.cap 5), 9), (.pos (.cap 6), 8), (.pos (.cap 7), 7),
    (.pos (.cap 8), 9), (.pos (.cap 9), 7), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 34),
    (.pos (.floor {1, 4} [0, 2, 5, 8]), 1), (.pos (.floor {3, 5} [0, 4, 6, 11]), 5), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 9),
    (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 9), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 8]), 9), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 10]), 6),
    (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 11]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 8, 12]), 6), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 9, 10, 11]), 2),
    (.pos (.floor {1, 2, 3, 4} [0, 2, 3, 4, 5, 8, 9, 13]), 9), (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 8, 10, 12]), 2), (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 8, 11, 12]), 2),
    (.pos (.contact 0 1), 7), (.pos (.contact 0 3), 2), (.pos (.contact 0 4), 2),
    (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 7), (.pos (.pair 2 6 (none : Option (Fin 14))), 2),
    (.pos (.nosilent 0 9 3 4), 11), (.pos (.sees 0 2 [3, 9, 10, 13]), 6), (.pos (.sees 0 3 [4, 9, 11, 13]), 6),
    (.pos (.sees 0 4 [5, 8, 12, 13]), 6), (.pos (.sees 0 5 [6, 10, 11, 12]), 11), (.pos (.sees 2 2 [3, 9, 10, 13]), 3),
    (.pos (.sees 2 3 [4, 9, 11, 13]), 8), (.pos (.sees 2 5 [6, 10, 11, 12]), 9), (.pos (.sees 6 0 [1, 7]), 8),
    (.pos (.sees 9 0 [1, 7]), 7), (.pos (.sees 13 5 [6, 10, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0100_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [293], [2129], [143], [151], [423], [1101], [2133], [4453], [3673], [9021], [5485], [6517], [], [], [], [], [], [], [], [9736], [10768], [12576], [7232], [9736], [10768], [7232], [130], [130], [7232]]

/-- The masks are those of the entries. -/
theorem base1_0100_leafM_ok : base1_0100_leafM = base1_0100_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_0100_plainE : base1_0100.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0100_inj : Function.Injective base1_0100.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0100_ok : Leaf.okPart base1_0100 [] base1_0100_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0100_chunk0 : Leaf.unkPartM base1_0100_leaf base1_0100_leafM (List.take 32 base1_0100_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0100_chunk1 : Leaf.unkPartM base1_0100_leaf base1_0100_leafM (List.take 32 (List.drop 32 base1_0100_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0100_chunk2 : Leaf.unkPartM base1_0100_leaf base1_0100_leafM (List.take 32 (List.drop 64 base1_0100_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0100_chunk3 : Leaf.unkPartM base1_0100_leaf base1_0100_leafM (List.take 32 (List.drop 96 base1_0100_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0100_chunk4 : Leaf.unkPartM base1_0100_leaf base1_0100_leafM (List.take 32 (List.drop 128 base1_0100_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0100_rest : Leaf.restPart base1_0100 base1_0100_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0100_checked : Leaf.check base1_0100 [] base1_0100_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0100) (ok := base1_0100_leaf) (chunks := [(List.take 32 base1_0100_U), (List.take 32 (List.drop 32 base1_0100_U)), (List.take 32 (List.drop 64 base1_0100_U)), (List.take 32 (List.drop 96 base1_0100_U)), (List.take 32 (List.drop 128 base1_0100_U))]) base1_0100_ok rfl ?_ base1_0100_leafM_ok ?_ base1_0100_rest
  · rw [base1_0100_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0100_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0100_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0100_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0100_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0100_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 101. A private group that is empty is not listed. -/
def base1_0101 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 4}, {2, 3}, {2, 4}, {3, 5}, {4, 5}, {2, 3, 5}],
   [8, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0101_nz : NeZero base1_0101.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0101_U : List (Fin base1_0101.n × Fin base1_0101.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base1_0101_unknowns : base1_0101.unknownList = base1_0101_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0101_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.cap 6), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {1, 5} [0, 2, 6]), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 9, 11, 13]), 1), (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 8, 10, 12]), 1),
    (.pos (.contact 0 1), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.sees 0 3 [4, 9, 11, 13]), 1),
    (.pos (.sees 0 4 [5, 8, 10, 12]), 1), (.pos (.sees 2 3 [4, 9, 11, 13]), 1), (.pos (.sees 6 0 [1, 7]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0101_leafM : List (List ℕ) :=
  [[], [], [], [], [], [69], [143], [10841], [5485], [], [], [10768], [5408], [10768], [130]]

/-- The masks are those of the entries. -/
theorem base1_0101_leafM_ok : base1_0101_leafM = base1_0101_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_0101_plainE : base1_0101.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0101_inj : Function.Injective base1_0101.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0101_ok : Leaf.okPart base1_0101 [] base1_0101_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0101_chunk0 : Leaf.unkPartM base1_0101_leaf base1_0101_leafM (List.take 32 base1_0101_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0101_chunk1 : Leaf.unkPartM base1_0101_leaf base1_0101_leafM (List.take 32 (List.drop 32 base1_0101_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0101_chunk2 : Leaf.unkPartM base1_0101_leaf base1_0101_leafM (List.take 32 (List.drop 64 base1_0101_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0101_chunk3 : Leaf.unkPartM base1_0101_leaf base1_0101_leafM (List.take 32 (List.drop 96 base1_0101_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0101_chunk4 : Leaf.unkPartM base1_0101_leaf base1_0101_leafM (List.take 32 (List.drop 128 base1_0101_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0101_rest : Leaf.restPart base1_0101 base1_0101_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0101_checked : Leaf.check base1_0101 [] base1_0101_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0101) (ok := base1_0101_leaf) (chunks := [(List.take 32 base1_0101_U), (List.take 32 (List.drop 32 base1_0101_U)), (List.take 32 (List.drop 64 base1_0101_U)), (List.take 32 (List.drop 96 base1_0101_U)), (List.take 32 (List.drop 128 base1_0101_U))]) base1_0101_ok rfl ?_ base1_0101_leafM_ok ?_ base1_0101_rest
  · rw [base1_0101_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0101_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0101_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0101_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0101_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0101_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 102. A private group that is empty is not listed. -/
def base1_0102 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 4}, {2, 3}, {2, 4}, {3, 5}, {4, 5}, {2, 4, 5}],
   [8, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0102_nz : NeZero base1_0102.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0102_U : List (Fin base1_0102.n × Fin base1_0102.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base1_0102_unknowns : base1_0102.unknownList = base1_0102_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0102_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 4), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1),
    (.pos (.floor {2, 3} [0, 3, 4, 9]), 1), (.pos (.floor {3, 5} [0, 4, 6, 11]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.pair 2 4 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 4 [5, 8, 10, 12, 13]), 1), (.pos (.sees 4 0 [1, 7]), 1), (.pos (.sees 4 4 [5, 8, 10, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0102_leafM : List (List ℕ) :=
  [[], [], [], [537], [2129], [], [], [], [], [13600], [130], [13600]]

/-- The masks are those of the entries. -/
theorem base1_0102_leafM_ok : base1_0102_leafM = base1_0102_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_0102_plainE : base1_0102.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0102_inj : Function.Injective base1_0102.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0102_ok : Leaf.okPart base1_0102 [] base1_0102_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0102_chunk0 : Leaf.unkPartM base1_0102_leaf base1_0102_leafM (List.take 32 base1_0102_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0102_chunk1 : Leaf.unkPartM base1_0102_leaf base1_0102_leafM (List.take 32 (List.drop 32 base1_0102_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0102_chunk2 : Leaf.unkPartM base1_0102_leaf base1_0102_leafM (List.take 32 (List.drop 64 base1_0102_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0102_chunk3 : Leaf.unkPartM base1_0102_leaf base1_0102_leafM (List.take 32 (List.drop 96 base1_0102_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0102_chunk4 : Leaf.unkPartM base1_0102_leaf base1_0102_leafM (List.take 32 (List.drop 128 base1_0102_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0102_rest : Leaf.restPart base1_0102 base1_0102_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0102_checked : Leaf.check base1_0102 [] base1_0102_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0102) (ok := base1_0102_leaf) (chunks := [(List.take 32 base1_0102_U), (List.take 32 (List.drop 32 base1_0102_U)), (List.take 32 (List.drop 64 base1_0102_U)), (List.take 32 (List.drop 96 base1_0102_U)), (List.take 32 (List.drop 128 base1_0102_U))]) base1_0102_ok rfl ?_ base1_0102_leafM_ok ?_ base1_0102_rest
  · rw [base1_0102_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0102_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0102_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0102_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0102_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0102_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 103. A private group that is empty is not listed. -/
def base1_0103 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 4}, {2, 3}, {2, 4}, {2, 5}, {3, 5}, {4, 5}, {3, 4, 5}],
   [8, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0103_nz : NeZero base1_0103.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0103_U : List (Fin base1_0103.n × Fin base1_0103.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (8 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (1 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (7 : Fin 15))]

theorem base1_0103_unknowns : base1_0103.unknownList = base1_0103_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0103_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.total), 1), (.pos (.cap 0), 7), (.pos (.cap 1), 1),
    (.pos (.cap 2), 6), (.pos (.cap 3), 2), (.pos (.cap 4), 2),
    (.pos (.cap 5), 2), (.pos (.cap 6), 1), (.pos (.cap 7), 1),
    (.pos (.cap 8), 2), (.pos (.paircap 6 9), 1), (.pos (.paircap 6 10), 1),
    (.pos (.paircap 9 13), 1), (.pos (.paircap 10 12), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 7),
    (.pos (.floor {2, 3} [0, 3, 4, 9]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 2), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 2),
    (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 8]), 2), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 8, 10]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 8]), 1),
    (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 9, 11, 12]), 1), (.pos (.floor {1, 2, 3, 4} [0, 2, 3, 4, 5, 8, 9, 10]), 1), (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 8, 10, 11, 13]), 1),
    (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 8, 12, 13, 14]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 6), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 9 3 4), 1),
    (.pos (.sees 0 2 [3, 9, 10, 11]), 1), (.pos (.sees 0 3 [4, 9, 12, 14]), 1), (.pos (.sees 0 4 [5, 8, 10, 13, 14]), 1),
    (.pos (.sees 0 5 [6, 11, 12, 13, 14]), 3), (.pos (.sees 2 2 [3, 9, 10, 11]), 2), (.pos (.sees 2 3 [4, 9, 12, 14]), 2),
    (.pos (.sees 2 5 [6, 11, 12, 13, 14]), 2), (.pos (.sees 6 0 [1, 7]), 1), (.pos (.sees 14 2 [3, 9, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0103_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [537], [143], [151], [423], [1325], [309], [6745], [1853], [11629], [29045], [], [], [], [], [], [3592], [21008], [25888], [30784], [3592], [21008], [30784], [130], [3592]]

/-- The masks are those of the entries. -/
theorem base1_0103_leafM_ok : base1_0103_leafM = base1_0103_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_0103_plainE : base1_0103.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0103_inj : Function.Injective base1_0103.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0103_ok : Leaf.okPart base1_0103 [] base1_0103_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0103_chunk0 : Leaf.unkPartM base1_0103_leaf base1_0103_leafM (List.take 32 base1_0103_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0103_chunk1 : Leaf.unkPartM base1_0103_leaf base1_0103_leafM (List.take 32 (List.drop 32 base1_0103_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0103_chunk2 : Leaf.unkPartM base1_0103_leaf base1_0103_leafM (List.take 32 (List.drop 64 base1_0103_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0103_chunk3 : Leaf.unkPartM base1_0103_leaf base1_0103_leafM (List.take 32 (List.drop 96 base1_0103_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0103_chunk4 : Leaf.unkPartM base1_0103_leaf base1_0103_leafM (List.take 32 (List.drop 128 base1_0103_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0103_rest : Leaf.restPart base1_0103 base1_0103_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0103_checked : Leaf.check base1_0103 [] base1_0103_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0103) (ok := base1_0103_leaf) (chunks := [(List.take 32 base1_0103_U), (List.take 32 (List.drop 32 base1_0103_U)), (List.take 32 (List.drop 64 base1_0103_U)), (List.take 32 (List.drop 96 base1_0103_U)), (List.take 32 (List.drop 128 base1_0103_U))]) base1_0103_ok rfl ?_ base1_0103_leafM_ok ?_ base1_0103_rest
  · rw [base1_0103_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0103_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0103_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0103_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0103_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0103_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 104. A private group that is empty is not listed. -/
def base1_0104 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 4}, {2, 4}, {2, 5}, {3, 5}, {4, 5}, {2, 3, 4}],
   [8, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0104_nz : NeZero base1_0104.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0104_U : List (Fin base1_0104.n × Fin base1_0104.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base1_0104_unknowns : base1_0104.unknownList = base1_0104_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0104_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 6), (.pos (.cap 1), 3), (.pos (.cap 2), 3),
    (.pos (.cap 3), 3), (.pos (.cap 4), 3), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 6),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 3), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 3), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 11]), 3),
    (.pos (.floor {1, 2, 3, 4} [0, 2, 3, 4, 5, 8, 9, 13]), 3), (.pos (.contact 0 1), 3), (.pos (.pair 1 3 (none : Option (Fin 14))), 2),
    (.pos (.pair 1 4 (none : Option (Fin 14))), 2), (.pos (.pair 1 5 (none : Option (Fin 14))), 2), (.pos (.pair 1 6 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 4 [5, 8, 9, 12, 13]), 3), (.pos (.sees 0 5 [6, 10, 11, 12]), 3), (.pos (.sees 1 2 [3, 9, 10, 13]), 1),
    (.pos (.sees 1 3 [4, 11, 13]), 1), (.pos (.sees 1 4 [5, 8, 9, 12, 13]), 1), (.pos (.sees 1 5 [6, 10, 11, 12]), 2),
    (.pos (.sees 2 5 [6, 10, 11, 12]), 3), (.pos (.sees 8 0 [1, 7]), 2), (.pos (.sees 12 2 [3, 9, 10, 13]), 3),
    (.pos (.sees 12 3 [4, 11, 13]), 3)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0104_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [143], [151], [3161], [9021], [], [], [], [], [], [13088], [7232], [9736], [10256], [13088], [7232], [7232], [130], [9736], [10256]]

/-- The masks are those of the entries. -/
theorem base1_0104_leafM_ok : base1_0104_leafM = base1_0104_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_0104_plainE : base1_0104.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0104_inj : Function.Injective base1_0104.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0104_ok : Leaf.okPart base1_0104 [] base1_0104_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0104_chunk0 : Leaf.unkPartM base1_0104_leaf base1_0104_leafM (List.take 32 base1_0104_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0104_chunk1 : Leaf.unkPartM base1_0104_leaf base1_0104_leafM (List.take 32 (List.drop 32 base1_0104_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0104_chunk2 : Leaf.unkPartM base1_0104_leaf base1_0104_leafM (List.take 32 (List.drop 64 base1_0104_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0104_chunk3 : Leaf.unkPartM base1_0104_leaf base1_0104_leafM (List.take 32 (List.drop 96 base1_0104_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0104_rest : Leaf.restPart base1_0104 base1_0104_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0104_checked : Leaf.check base1_0104 [] base1_0104_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0104) (ok := base1_0104_leaf) (chunks := [(List.take 32 base1_0104_U), (List.take 32 (List.drop 32 base1_0104_U)), (List.take 32 (List.drop 64 base1_0104_U)), (List.take 32 (List.drop 96 base1_0104_U))]) base1_0104_ok rfl ?_ base1_0104_leafM_ok ?_ base1_0104_rest
  · rw [base1_0104_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0104_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0104_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0104_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0104_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 105. A private group that is empty is not listed. -/
def base1_0105 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 4}, {2, 4}, {3, 5}, {4, 5}, {2, 3, 5}],
   [8, 4, 3, 3, 3, 2, 2, 2, 1, 2, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0105_nz : NeZero base1_0105.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0105_U : List (Fin base1_0105.n × Fin base1_0105.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (8 : Fin 13))]

theorem base1_0105_unknowns : base1_0105.unknownList = base1_0105_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0105_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.paircap 4 6), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {1, 3} [0, 2, 4]), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 8, 9]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 12]), 1),
    (.pos (.contact 0 1), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.sees 0 4 [5, 8, 9, 11]), 1),
    (.pos (.sees 0 5 [6, 10, 11, 12]), 1), (.pos (.sees 2 5 [6, 10, 11, 12]), 1), (.pos (.sees 11 2 [3, 9, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0105_leafM : List (List ℕ) :=
  [[], [], [], [], [], [21], [143], [813], [5209], [], [], [2848], [7232], [7232], [4616]]

/-- The masks are those of the entries. -/
theorem base1_0105_leafM_ok : base1_0105_leafM = base1_0105_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_0105_plainE : base1_0105.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0105_inj : Function.Injective base1_0105.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0105_ok : Leaf.okPart base1_0105 [] base1_0105_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0105_chunk0 : Leaf.unkPartM base1_0105_leaf base1_0105_leafM (List.take 32 base1_0105_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0105_chunk1 : Leaf.unkPartM base1_0105_leaf base1_0105_leafM (List.take 32 (List.drop 32 base1_0105_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0105_chunk2 : Leaf.unkPartM base1_0105_leaf base1_0105_leafM (List.take 32 (List.drop 64 base1_0105_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0105_chunk3 : Leaf.unkPartM base1_0105_leaf base1_0105_leafM (List.take 32 (List.drop 96 base1_0105_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0105_rest : Leaf.restPart base1_0105 base1_0105_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0105_checked : Leaf.check base1_0105 [] base1_0105_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0105) (ok := base1_0105_leaf) (chunks := [(List.take 32 base1_0105_U), (List.take 32 (List.drop 32 base1_0105_U)), (List.take 32 (List.drop 64 base1_0105_U)), (List.take 32 (List.drop 96 base1_0105_U))]) base1_0105_ok rfl ?_ base1_0105_leafM_ok ?_ base1_0105_rest
  · rw [base1_0105_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0105_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0105_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0105_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0105_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 106. A private group that is empty is not listed. -/
def base1_0106 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 4}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {2, 3, 5}],
   [8, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0106_nz : NeZero base1_0106.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0106_U : List (Fin base1_0106.n × Fin base1_0106.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (8 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (14 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (1 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (5 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15))]

theorem base1_0106_unknowns : base1_0106.unknownList = base1_0106_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0106_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 6), (.pos (.cap 1), 3), (.pos (.cap 2), 3),
    (.pos (.cap 3), 3), (.pos (.cap 4), 3), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 6),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 3), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 3), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 12, 14]), 3),
    (.pos (.floor {1, 2, 3, 4} [0, 2, 3, 4, 5, 8, 9, 11]), 3), (.pos (.contact 0 1), 3), (.pos (.pair 1 3 (none : Option (Fin 15))), 2),
    (.pos (.pair 1 4 (none : Option (Fin 15))), 2), (.pos (.pair 1 5 (none : Option (Fin 15))), 1), (.pos (.pair 1 6 (none : Option (Fin 15))), 2),
    (.pos (.sees 0 4 [5, 8, 9, 11, 13]), 3), (.pos (.sees 0 5 [6, 10, 12, 13, 14]), 3), (.pos (.sees 1 2 [3, 9, 10, 14]), 1),
    (.pos (.sees 1 3 [4, 11, 12, 14]), 1), (.pos (.sees 1 4 [5, 8, 9, 11, 13]), 2), (.pos (.sees 1 5 [6, 10, 12, 13, 14]), 1),
    (.pos (.sees 2 5 [6, 10, 12, 13, 14]), 3), (.pos (.sees 8 0 [1, 7]), 1), (.pos (.sees 13 2 [3, 9, 10, 14]), 3),
    (.pos (.sees 13 3 [4, 11, 12, 14]), 3)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0106_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [143], [151], [21593], [2877], [], [], [], [], [], [11040], [29760], [17928], [22544], [11040], [29760], [29760], [130], [17928], [22544]]

/-- The masks are those of the entries. -/
theorem base1_0106_leafM_ok : base1_0106_leafM = base1_0106_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_0106_plainE : base1_0106.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0106_inj : Function.Injective base1_0106.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0106_ok : Leaf.okPart base1_0106 [] base1_0106_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0106_chunk0 : Leaf.unkPartM base1_0106_leaf base1_0106_leafM (List.take 32 base1_0106_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0106_chunk1 : Leaf.unkPartM base1_0106_leaf base1_0106_leafM (List.take 32 (List.drop 32 base1_0106_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0106_chunk2 : Leaf.unkPartM base1_0106_leaf base1_0106_leafM (List.take 32 (List.drop 64 base1_0106_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0106_chunk3 : Leaf.unkPartM base1_0106_leaf base1_0106_leafM (List.take 32 (List.drop 96 base1_0106_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0106_chunk4 : Leaf.unkPartM base1_0106_leaf base1_0106_leafM (List.take 32 (List.drop 128 base1_0106_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0106_rest : Leaf.restPart base1_0106 base1_0106_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0106_checked : Leaf.check base1_0106 [] base1_0106_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0106) (ok := base1_0106_leaf) (chunks := [(List.take 32 base1_0106_U), (List.take 32 (List.drop 32 base1_0106_U)), (List.take 32 (List.drop 64 base1_0106_U)), (List.take 32 (List.drop 96 base1_0106_U)), (List.take 32 (List.drop 128 base1_0106_U))]) base1_0106_ok rfl ?_ base1_0106_leafM_ok ?_ base1_0106_rest
  · rw [base1_0106_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0106_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0106_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0106_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0106_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0106_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 107. A private group that is empty is not listed. -/
def base1_0107 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 4}, {2, 4}, {3, 5}, {2, 4, 5}],
   [8, 4, 3, 3, 3, 2, 2, 2, 1, 2, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0107_nz : NeZero base1_0107.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0107_U : List (Fin base1_0107.n × Fin base1_0107.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((1 : Fin 12), (11 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((2 : Fin 12), (11 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (8 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (8 : Fin 12)), ((4 : Fin 12), (9 : Fin 12)), ((4 : Fin 12), (11 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (10 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (8 : Fin 12)), ((6 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (10 : Fin 12)), ((7 : Fin 12), (11 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (3 : Fin 12)), ((8 : Fin 12), (4 : Fin 12)), ((8 : Fin 12), (6 : Fin 12)), ((8 : Fin 12), (10 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (4 : Fin 12)), ((9 : Fin 12), (6 : Fin 12)), ((9 : Fin 12), (7 : Fin 12)), ((9 : Fin 12), (10 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (5 : Fin 12)), ((10 : Fin 12), (7 : Fin 12)), ((10 : Fin 12), (8 : Fin 12)), ((10 : Fin 12), (9 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (1 : Fin 12)), ((11 : Fin 12), (2 : Fin 12)), ((11 : Fin 12), (4 : Fin 12)), ((11 : Fin 12), (7 : Fin 12))]

theorem base1_0107_unknowns : base1_0107.unknownList = base1_0107_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0107_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 1), 2), (.pos (.cap 5), 2),
    (.pos (.paircap 4 6), 2), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 3), (.pos (.floor {2, 4} [0, 3, 5, 9]), 2),
    (.pos (.impossibleFloor {3, 5} [0, 4, 6, 10]), 3), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 8]), 2), (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 10]), 2),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.contact 0 4), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.pair 1 5 (none : Option (Fin 12))), 2),
    (.pos (.sees 0 4 [5, 8, 9, 11]), 1), (.pos (.sees 0 5 [6, 10, 11]), 1), (.pos (.sees 1 2 [3, 9, 11]), 2),
    (.pos (.sees 5 5 [6, 10, 11]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0107_leafM : List (List ℕ) :=
  [[], [], [], [], [], [553], [], [423], [1107], [], [], [], [], [], [], [2848], [3136], [2568], [3136]]

/-- The masks are those of the entries. -/
theorem base1_0107_leafM_ok : base1_0107_leafM = base1_0107_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_0107_plainE : base1_0107.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0107_inj : Function.Injective base1_0107.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0107_ok : Leaf.okPart base1_0107 [] base1_0107_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0107_chunk0 : Leaf.unkPartM base1_0107_leaf base1_0107_leafM (List.take 32 base1_0107_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0107_chunk1 : Leaf.unkPartM base1_0107_leaf base1_0107_leafM (List.take 32 (List.drop 32 base1_0107_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0107_chunk2 : Leaf.unkPartM base1_0107_leaf base1_0107_leafM (List.take 32 (List.drop 64 base1_0107_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0107_chunk3 : Leaf.unkPartM base1_0107_leaf base1_0107_leafM (List.take 32 (List.drop 96 base1_0107_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0107_rest : Leaf.restPart base1_0107 base1_0107_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0107_checked : Leaf.check base1_0107 [] base1_0107_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0107) (ok := base1_0107_leaf) (chunks := [(List.take 32 base1_0107_U), (List.take 32 (List.drop 32 base1_0107_U)), (List.take 32 (List.drop 64 base1_0107_U)), (List.take 32 (List.drop 96 base1_0107_U))]) base1_0107_ok rfl ?_ base1_0107_leafM_ok ?_ base1_0107_rest
  · rw [base1_0107_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0107_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0107_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0107_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0107_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 108. A private group that is empty is not listed. -/
def base1_0108 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 4}, {2, 4}, {2, 5}, {3, 5}, {3, 4, 5}],
   [8, 4, 3, 3, 3, 2, 2, 2, 1, 2, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0108_nz : NeZero base1_0108.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0108_U : List (Fin base1_0108.n × Fin base1_0108.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (7 : Fin 13))]

theorem base1_0108_unknowns : base1_0108.unknownList = base1_0108_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0108_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.paircap 4 6), 1), (.pos (.paircap 4 10), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2),
    (.pos (.floor {1, 3} [0, 2, 4]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 8, 9]), 1),
    (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 11]), 1), (.pos (.contact 0 1), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.sees 0 4 [5, 8, 9, 12]), 1), (.pos (.sees 0 5 [6, 10, 11, 12]), 1), (.pos (.sees 2 5 [6, 10, 11, 12]), 1),
    (.pos (.sees 12 2 [3, 9, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0108_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [21], [143], [813], [3161], [], [], [4896], [7232], [7232], [1544]]

/-- The masks are those of the entries. -/
theorem base1_0108_leafM_ok : base1_0108_leafM = base1_0108_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_0108_plainE : base1_0108.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0108_inj : Function.Injective base1_0108.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0108_ok : Leaf.okPart base1_0108 [] base1_0108_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0108_chunk0 : Leaf.unkPartM base1_0108_leaf base1_0108_leafM (List.take 32 base1_0108_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0108_chunk1 : Leaf.unkPartM base1_0108_leaf base1_0108_leafM (List.take 32 (List.drop 32 base1_0108_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0108_chunk2 : Leaf.unkPartM base1_0108_leaf base1_0108_leafM (List.take 32 (List.drop 64 base1_0108_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0108_chunk3 : Leaf.unkPartM base1_0108_leaf base1_0108_leafM (List.take 32 (List.drop 96 base1_0108_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0108_rest : Leaf.restPart base1_0108 base1_0108_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0108_checked : Leaf.check base1_0108 [] base1_0108_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0108) (ok := base1_0108_leaf) (chunks := [(List.take 32 base1_0108_U), (List.take 32 (List.drop 32 base1_0108_U)), (List.take 32 (List.drop 64 base1_0108_U)), (List.take 32 (List.drop 96 base1_0108_U))]) base1_0108_ok rfl ?_ base1_0108_leafM_ok ?_ base1_0108_rest
  · rw [base1_0108_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0108_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0108_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0108_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0108_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 109. A private group that is empty is not listed. -/
def base1_0109 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 4}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {2, 4, 5}],
   [8, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0109_nz : NeZero base1_0109.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0109_U : List (Fin base1_0109.n × Fin base1_0109.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base1_0109_unknowns : base1_0109.unknownList = base1_0109_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0109_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 3), 1), (.pos (.cap 4), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 12]), 1),
    (.pos (.floor {1, 2, 3, 4} [0, 2, 3, 4, 5, 8, 9, 11]), 1), (.pos (.contact 0 1), 1), (.pos (.pair 1 5 (none : Option (Fin 14))), 1),
    (.pos (.pair 1 6 (none : Option (Fin 14))), 1), (.pos (.sees 0 4 [5, 8, 9, 11, 13]), 1), (.pos (.sees 0 5 [6, 10, 12, 13]), 1),
    (.pos (.sees 1 2 [3, 9, 10, 13]), 1), (.pos (.sees 1 3 [4, 11, 12]), 1), (.pos (.sees 2 5 [6, 10, 12, 13]), 1),
    (.pos (.sees 8 0 [1, 7]), 1), (.pos (.sees 13 3 [4, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0109_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [143], [151], [5209], [2877], [], [], [], [11040], [13376], [9736], [6160], [13376], [130], [6160]]

/-- The masks are those of the entries. -/
theorem base1_0109_leafM_ok : base1_0109_leafM = base1_0109_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_0109_plainE : base1_0109.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0109_inj : Function.Injective base1_0109.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0109_ok : Leaf.okPart base1_0109 [] base1_0109_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0109_chunk0 : Leaf.unkPartM base1_0109_leaf base1_0109_leafM (List.take 32 base1_0109_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0109_chunk1 : Leaf.unkPartM base1_0109_leaf base1_0109_leafM (List.take 32 (List.drop 32 base1_0109_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0109_chunk2 : Leaf.unkPartM base1_0109_leaf base1_0109_leafM (List.take 32 (List.drop 64 base1_0109_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0109_chunk3 : Leaf.unkPartM base1_0109_leaf base1_0109_leafM (List.take 32 (List.drop 96 base1_0109_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0109_chunk4 : Leaf.unkPartM base1_0109_leaf base1_0109_leafM (List.take 32 (List.drop 128 base1_0109_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0109_rest : Leaf.restPart base1_0109 base1_0109_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0109_checked : Leaf.check base1_0109 [] base1_0109_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0109) (ok := base1_0109_leaf) (chunks := [(List.take 32 base1_0109_U), (List.take 32 (List.drop 32 base1_0109_U)), (List.take 32 (List.drop 64 base1_0109_U)), (List.take 32 (List.drop 96 base1_0109_U)), (List.take 32 (List.drop 128 base1_0109_U))]) base1_0109_ok rfl ?_ base1_0109_leafM_ok ?_ base1_0109_rest
  · rw [base1_0109_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0109_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0109_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0109_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0109_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0109_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 110. A private group that is empty is not listed. -/
def base1_0110 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 3}, {4, 5}, {1, 4, 5}],
   [8, 4, 3, 3, 3, 2, 2, 2, 3, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0110_nz : NeZero base1_0110.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0110_U : List (Fin base1_0110.n × Fin base1_0110.n) :=
  [((0 : Fin 11), (0 : Fin 11)), ((0 : Fin 11), (1 : Fin 11)), ((0 : Fin 11), (2 : Fin 11)), ((0 : Fin 11), (3 : Fin 11)), ((0 : Fin 11), (4 : Fin 11)), ((0 : Fin 11), (5 : Fin 11)), ((0 : Fin 11), (6 : Fin 11)), ((0 : Fin 11), (7 : Fin 11)), ((0 : Fin 11), (8 : Fin 11)), ((0 : Fin 11), (9 : Fin 11)), ((0 : Fin 11), (10 : Fin 11)), ((1 : Fin 11), (0 : Fin 11)), ((1 : Fin 11), (2 : Fin 11)), ((1 : Fin 11), (3 : Fin 11)), ((1 : Fin 11), (4 : Fin 11)), ((1 : Fin 11), (5 : Fin 11)), ((1 : Fin 11), (6 : Fin 11)), ((1 : Fin 11), (8 : Fin 11)), ((1 : Fin 11), (9 : Fin 11)), ((1 : Fin 11), (10 : Fin 11)), ((2 : Fin 11), (0 : Fin 11)), ((2 : Fin 11), (1 : Fin 11)), ((2 : Fin 11), (3 : Fin 11)), ((2 : Fin 11), (4 : Fin 11)), ((2 : Fin 11), (5 : Fin 11)), ((2 : Fin 11), (6 : Fin 11)), ((2 : Fin 11), (8 : Fin 11)), ((2 : Fin 11), (9 : Fin 11)), ((3 : Fin 11), (0 : Fin 11)), ((3 : Fin 11), (1 : Fin 11)), ((3 : Fin 11), (2 : Fin 11)), ((3 : Fin 11), (4 : Fin 11)), ((3 : Fin 11), (5 : Fin 11)), ((3 : Fin 11), (6 : Fin 11)), ((3 : Fin 11), (7 : Fin 11)), ((3 : Fin 11), (9 : Fin 11)), ((3 : Fin 11), (10 : Fin 11)), ((4 : Fin 11), (0 : Fin 11)), ((4 : Fin 11), (1 : Fin 11)), ((4 : Fin 11), (2 : Fin 11)), ((4 : Fin 11), (3 : Fin 11)), ((4 : Fin 11), (5 : Fin 11)), ((4 : Fin 11), (6 : Fin 11)), ((4 : Fin 11), (7 : Fin 11)), ((4 : Fin 11), (9 : Fin 11)), ((4 : Fin 11), (10 : Fin 11)), ((5 : Fin 11), (0 : Fin 11)), ((5 : Fin 11), (1 : Fin 11)), ((5 : Fin 11), (2 : Fin 11)), ((5 : Fin 11), (3 : Fin 11)), ((5 : Fin 11), (4 : Fin 11)), ((5 : Fin 11), (6 : Fin 11)), ((5 : Fin 11), (7 : Fin 11)), ((5 : Fin 11), (8 : Fin 11)), ((6 : Fin 11), (0 : Fin 11)), ((6 : Fin 11), (1 : Fin 11)), ((6 : Fin 11), (2 : Fin 11)), ((6 : Fin 11), (3 : Fin 11)), ((6 : Fin 11), (4 : Fin 11)), ((6 : Fin 11), (5 : Fin 11)), ((6 : Fin 11), (7 : Fin 11)), ((6 : Fin 11), (8 : Fin 11)), ((7 : Fin 11), (0 : Fin 11)), ((7 : Fin 11), (3 : Fin 11)), ((7 : Fin 11), (4 : Fin 11)), ((7 : Fin 11), (5 : Fin 11)), ((7 : Fin 11), (6 : Fin 11)), ((7 : Fin 11), (8 : Fin 11)), ((7 : Fin 11), (9 : Fin 11)), ((8 : Fin 11), (0 : Fin 11)), ((8 : Fin 11), (1 : Fin 11)), ((8 : Fin 11), (2 : Fin 11)), ((8 : Fin 11), (5 : Fin 11)), ((8 : Fin 11), (6 : Fin 11)), ((8 : Fin 11), (7 : Fin 11)), ((8 : Fin 11), (9 : Fin 11)), ((8 : Fin 11), (10 : Fin 11)), ((9 : Fin 11), (0 : Fin 11)), ((9 : Fin 11), (1 : Fin 11)), ((9 : Fin 11), (2 : Fin 11)), ((9 : Fin 11), (3 : Fin 11)), ((9 : Fin 11), (4 : Fin 11)), ((9 : Fin 11), (7 : Fin 11)), ((9 : Fin 11), (8 : Fin 11)), ((10 : Fin 11), (0 : Fin 11)), ((10 : Fin 11), (1 : Fin 11)), ((10 : Fin 11), (3 : Fin 11)), ((10 : Fin 11), (4 : Fin 11)), ((10 : Fin 11), (8 : Fin 11))]

theorem base1_0110_unknowns : base1_0110.unknownList = base1_0110_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0110_leaf : List (Row 11 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.paircap 3 4), 1), (.pos (.paircap 5 6), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2),
    (.pos (.impossibleFloor {2, 3} [0, 3, 4, 8]), 2), (.pos (.innerFloor {2, 3} [0, 3, 4, 8]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1),
    (.pos (.impossibleFloor {0, 2, 3} [0, 1, 3, 4, 8]), 2), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 9, 10]), 1),
    (.pos (.impossibleFloor {0, 1, 2, 3} [0, 1, 2, 3, 4, 7, 8]), 2), (.pos (.contact 0 1), 1), (.pos (.contact 0 6), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.sees 0 4 [5, 9, 10]), 1), (.pos (.sees 3 5 [6, 9, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0110_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [281], [143], [], [285], [1637], [], [], [], [], [1568], [1600]]

/-- The masks are those of the entries. -/
theorem base1_0110_leafM_ok : base1_0110_leafM = base1_0110_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_0110_plainE : base1_0110.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0110_inj : Function.Injective base1_0110.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0110_ok : Leaf.okPart base1_0110 [] base1_0110_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0110_chunk0 : Leaf.unkPartM base1_0110_leaf base1_0110_leafM (List.take 32 base1_0110_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0110_chunk1 : Leaf.unkPartM base1_0110_leaf base1_0110_leafM (List.take 32 (List.drop 32 base1_0110_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0110_chunk2 : Leaf.unkPartM base1_0110_leaf base1_0110_leafM (List.take 32 (List.drop 64 base1_0110_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0110_rest : Leaf.restPart base1_0110 base1_0110_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0110_checked : Leaf.check base1_0110 [] base1_0110_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0110) (ok := base1_0110_leaf) (chunks := [(List.take 32 base1_0110_U), (List.take 32 (List.drop 32 base1_0110_U)), (List.take 32 (List.drop 64 base1_0110_U))]) base1_0110_ok rfl ?_ base1_0110_leafM_ok ?_ base1_0110_rest
  · rw [base1_0110_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0110_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0110_chunk1
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0110_chunk2

/-- The labels, the sizes of their classes and the ordered edge total of
representative 111. A private group that is empty is not listed. -/
def base1_0111 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 3}, {2, 4}, {3, 5}, {4, 5}, {1, 4, 5}],
   [8, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0111_nz : NeZero base1_0111.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0111_U : List (Fin base1_0111.n × Fin base1_0111.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (8 : Fin 13))]

theorem base1_0111_unknowns : base1_0111.unknownList = base1_0111_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0111_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 2), 2), (.pos (.cap 3), 1),
    (.pos (.cap 4), 1), (.pos (.cap 5), 1), (.pos (.cap 6), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 3), (.pos (.impossibleFloor {2, 3} [0, 3, 4, 8]), 3), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1),
    (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 8, 9]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 8, 10]), 1),
    (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 9, 11, 12]), 1), (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 10, 11, 12]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.pair 1 5 (none : Option (Fin 13))), 1), (.pos (.pair 1 6 (none : Option (Fin 13))), 1), (.pos (.nosilent 0 8 3 4), 1),
    (.pos (.sees 0 5 [6, 10, 11, 12]), 1), (.pos (.sees 2 2 [3, 8, 9]), 1), (.pos (.sees 2 3 [4, 8, 10]), 1),
    (.pos (.sees 5 1 [2, 7, 12]), 1), (.pos (.sees 6 1 [2, 7, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0111_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [143], [151], [825], [1369], [6765], [7285], [], [], [], [], [], [], [], [7232], [776], [1296], [4228], [4228]]

/-- The masks are those of the entries. -/
theorem base1_0111_leafM_ok : base1_0111_leafM = base1_0111_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_0111_plainE : base1_0111.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0111_inj : Function.Injective base1_0111.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0111_ok : Leaf.okPart base1_0111 [] base1_0111_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0111_chunk0 : Leaf.unkPartM base1_0111_leaf base1_0111_leafM (List.take 32 base1_0111_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0111_chunk1 : Leaf.unkPartM base1_0111_leaf base1_0111_leafM (List.take 32 (List.drop 32 base1_0111_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0111_chunk2 : Leaf.unkPartM base1_0111_leaf base1_0111_leafM (List.take 32 (List.drop 64 base1_0111_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0111_chunk3 : Leaf.unkPartM base1_0111_leaf base1_0111_leafM (List.take 32 (List.drop 96 base1_0111_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0111_rest : Leaf.restPart base1_0111 base1_0111_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0111_checked : Leaf.check base1_0111 [] base1_0111_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0111) (ok := base1_0111_leaf) (chunks := [(List.take 32 base1_0111_U), (List.take 32 (List.drop 32 base1_0111_U)), (List.take 32 (List.drop 64 base1_0111_U)), (List.take 32 (List.drop 96 base1_0111_U))]) base1_0111_ok rfl ?_ base1_0111_leafM_ok ?_ base1_0111_rest
  · rw [base1_0111_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0111_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0111_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0111_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0111_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 112. A private group that is empty is not listed. -/
def base1_0112 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 3}, {2, 4}, {3, 5}, {4, 5}, {1, 4, 5}],
   [8, 4, 3, 3, 3, 2, 2, 2, 1, 2, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0112_nz : NeZero base1_0112.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0112_U : List (Fin base1_0112.n × Fin base1_0112.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (8 : Fin 13))]

theorem base1_0112_unknowns : base1_0112.unknownList = base1_0112_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0112_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 3), 1),
    (.pos (.paircap 4 6), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {2, 3} [0, 3, 4, 8]), 1),
    (.pos (.floor {2, 4} [0, 3, 5, 9]), 1), (.pos (.floor {3, 5} [0, 4, 6, 10]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.pair 1 4 (none : Option (Fin 13))), 1), (.pos (.pair 1 5 (none : Option (Fin 13))), 1), (.pos (.nosilent 0 8 3 4), 1),
    (.pos (.sees 0 4 [5, 9, 11, 12]), 1), (.pos (.sees 0 5 [6, 10, 11, 12]), 1), (.pos (.sees 1 2 [3, 8, 9]), 1),
    (.pos (.sees 1 5 [6, 10, 11, 12]), 1), (.pos (.sees 3 5 [6, 10, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0112_leafM : List (List ℕ) :=
  [[], [], [], [], [], [281], [553], [1105], [143], [], [], [], [], [], [], [6688], [7232], [776], [7232], [7232]]

/-- The masks are those of the entries. -/
theorem base1_0112_leafM_ok : base1_0112_leafM = base1_0112_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_0112_plainE : base1_0112.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0112_inj : Function.Injective base1_0112.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0112_ok : Leaf.okPart base1_0112 [] base1_0112_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0112_chunk0 : Leaf.unkPartM base1_0112_leaf base1_0112_leafM (List.take 32 base1_0112_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0112_chunk1 : Leaf.unkPartM base1_0112_leaf base1_0112_leafM (List.take 32 (List.drop 32 base1_0112_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0112_chunk2 : Leaf.unkPartM base1_0112_leaf base1_0112_leafM (List.take 32 (List.drop 64 base1_0112_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0112_chunk3 : Leaf.unkPartM base1_0112_leaf base1_0112_leafM (List.take 32 (List.drop 96 base1_0112_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0112_rest : Leaf.restPart base1_0112 base1_0112_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0112_checked : Leaf.check base1_0112 [] base1_0112_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0112) (ok := base1_0112_leaf) (chunks := [(List.take 32 base1_0112_U), (List.take 32 (List.drop 32 base1_0112_U)), (List.take 32 (List.drop 64 base1_0112_U)), (List.take 32 (List.drop 96 base1_0112_U))]) base1_0112_ok rfl ?_ base1_0112_leafM_ok ?_ base1_0112_rest
  · rw [base1_0112_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0112_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0112_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0112_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0112_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 113. A private group that is empty is not listed. -/
def base1_0113 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 3}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {1, 4, 5}],
   [8, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0113_nz : NeZero base1_0113.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0113_U : List (Fin base1_0113.n × Fin base1_0113.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (8 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (8 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (1 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (7 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (8 : Fin 15))]

theorem base1_0113_unknowns : base1_0113.unknownList = base1_0113_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0113_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 2), 2), (.pos (.cap 3), 1),
    (.pos (.cap 4), 1), (.pos (.cap 5), 1), (.pos (.cap 6), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 3), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 1),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 8, 9, 11]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 8, 10, 12]), 1), (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 9, 10, 13, 14]), 1),
    (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 11, 12, 13, 14]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 6), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.pair 1 5 (none : Option (Fin 15))), 1),
    (.pos (.pair 1 6 (none : Option (Fin 15))), 1), (.pos (.nosilent 0 8 3 4), 1), (.pos (.sees 0 4 [5, 9, 11, 13, 14]), 1),
    (.pos (.sees 2 2 [3, 8, 9, 10]), 1), (.pos (.sees 2 3 [4, 8, 11, 12]), 1), (.pos (.sees 5 1 [2, 7, 14]), 1),
    (.pos (.sees 6 1 [2, 7, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0113_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [143], [151], [2873], [5465], [26221], [30837], [], [], [], [], [], [], [], [27168], [1800], [6416], [16516], [16516]]

/-- The masks are those of the entries. -/
theorem base1_0113_leafM_ok : base1_0113_leafM = base1_0113_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_0113_plainE : base1_0113.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0113_inj : Function.Injective base1_0113.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0113_ok : Leaf.okPart base1_0113 [] base1_0113_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0113_chunk0 : Leaf.unkPartM base1_0113_leaf base1_0113_leafM (List.take 32 base1_0113_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0113_chunk1 : Leaf.unkPartM base1_0113_leaf base1_0113_leafM (List.take 32 (List.drop 32 base1_0113_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0113_chunk2 : Leaf.unkPartM base1_0113_leaf base1_0113_leafM (List.take 32 (List.drop 64 base1_0113_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0113_chunk3 : Leaf.unkPartM base1_0113_leaf base1_0113_leafM (List.take 32 (List.drop 96 base1_0113_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0113_chunk4 : Leaf.unkPartM base1_0113_leaf base1_0113_leafM (List.take 32 (List.drop 128 base1_0113_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0113_rest : Leaf.restPart base1_0113 base1_0113_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0113_checked : Leaf.check base1_0113 [] base1_0113_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0113) (ok := base1_0113_leaf) (chunks := [(List.take 32 base1_0113_U), (List.take 32 (List.drop 32 base1_0113_U)), (List.take 32 (List.drop 64 base1_0113_U)), (List.take 32 (List.drop 96 base1_0113_U)), (List.take 32 (List.drop 128 base1_0113_U))]) base1_0113_ok rfl ?_ base1_0113_leafM_ok ?_ base1_0113_rest
  · rw [base1_0113_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0113_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0113_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0113_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0113_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0113_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 114. A private group that is empty is not listed. -/
def base1_0114 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 4}, {3, 5}, {1, 4, 5}],
   [8, 4, 3, 3, 3, 2, 2, 2, 3, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0114_nz : NeZero base1_0114.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0114_U : List (Fin base1_0114.n × Fin base1_0114.n) :=
  [((0 : Fin 11), (0 : Fin 11)), ((0 : Fin 11), (1 : Fin 11)), ((0 : Fin 11), (2 : Fin 11)), ((0 : Fin 11), (3 : Fin 11)), ((0 : Fin 11), (4 : Fin 11)), ((0 : Fin 11), (5 : Fin 11)), ((0 : Fin 11), (6 : Fin 11)), ((0 : Fin 11), (7 : Fin 11)), ((0 : Fin 11), (8 : Fin 11)), ((0 : Fin 11), (9 : Fin 11)), ((0 : Fin 11), (10 : Fin 11)), ((1 : Fin 11), (0 : Fin 11)), ((1 : Fin 11), (2 : Fin 11)), ((1 : Fin 11), (3 : Fin 11)), ((1 : Fin 11), (4 : Fin 11)), ((1 : Fin 11), (5 : Fin 11)), ((1 : Fin 11), (6 : Fin 11)), ((1 : Fin 11), (8 : Fin 11)), ((1 : Fin 11), (9 : Fin 11)), ((1 : Fin 11), (10 : Fin 11)), ((2 : Fin 11), (0 : Fin 11)), ((2 : Fin 11), (1 : Fin 11)), ((2 : Fin 11), (3 : Fin 11)), ((2 : Fin 11), (4 : Fin 11)), ((2 : Fin 11), (5 : Fin 11)), ((2 : Fin 11), (6 : Fin 11)), ((2 : Fin 11), (8 : Fin 11)), ((2 : Fin 11), (9 : Fin 11)), ((3 : Fin 11), (0 : Fin 11)), ((3 : Fin 11), (1 : Fin 11)), ((3 : Fin 11), (2 : Fin 11)), ((3 : Fin 11), (4 : Fin 11)), ((3 : Fin 11), (5 : Fin 11)), ((3 : Fin 11), (6 : Fin 11)), ((3 : Fin 11), (7 : Fin 11)), ((3 : Fin 11), (9 : Fin 11)), ((3 : Fin 11), (10 : Fin 11)), ((4 : Fin 11), (0 : Fin 11)), ((4 : Fin 11), (1 : Fin 11)), ((4 : Fin 11), (2 : Fin 11)), ((4 : Fin 11), (3 : Fin 11)), ((4 : Fin 11), (5 : Fin 11)), ((4 : Fin 11), (6 : Fin 11)), ((4 : Fin 11), (7 : Fin 11)), ((4 : Fin 11), (8 : Fin 11)), ((4 : Fin 11), (10 : Fin 11)), ((5 : Fin 11), (0 : Fin 11)), ((5 : Fin 11), (1 : Fin 11)), ((5 : Fin 11), (2 : Fin 11)), ((5 : Fin 11), (3 : Fin 11)), ((5 : Fin 11), (4 : Fin 11)), ((5 : Fin 11), (6 : Fin 11)), ((5 : Fin 11), (7 : Fin 11)), ((5 : Fin 11), (9 : Fin 11)), ((6 : Fin 11), (0 : Fin 11)), ((6 : Fin 11), (1 : Fin 11)), ((6 : Fin 11), (2 : Fin 11)), ((6 : Fin 11), (3 : Fin 11)), ((6 : Fin 11), (4 : Fin 11)), ((6 : Fin 11), (5 : Fin 11)), ((6 : Fin 11), (7 : Fin 11)), ((6 : Fin 11), (8 : Fin 11)), ((7 : Fin 11), (0 : Fin 11)), ((7 : Fin 11), (3 : Fin 11)), ((7 : Fin 11), (4 : Fin 11)), ((7 : Fin 11), (5 : Fin 11)), ((7 : Fin 11), (6 : Fin 11)), ((7 : Fin 11), (8 : Fin 11)), ((7 : Fin 11), (9 : Fin 11)), ((8 : Fin 11), (0 : Fin 11)), ((8 : Fin 11), (1 : Fin 11)), ((8 : Fin 11), (2 : Fin 11)), ((8 : Fin 11), (4 : Fin 11)), ((8 : Fin 11), (6 : Fin 11)), ((8 : Fin 11), (7 : Fin 11)), ((8 : Fin 11), (9 : Fin 11)), ((9 : Fin 11), (0 : Fin 11)), ((9 : Fin 11), (1 : Fin 11)), ((9 : Fin 11), (2 : Fin 11)), ((9 : Fin 11), (3 : Fin 11)), ((9 : Fin 11), (5 : Fin 11)), ((9 : Fin 11), (7 : Fin 11)), ((9 : Fin 11), (8 : Fin 11)), ((10 : Fin 11), (0 : Fin 11)), ((10 : Fin 11), (1 : Fin 11)), ((10 : Fin 11), (3 : Fin 11)), ((10 : Fin 11), (4 : Fin 11))]

theorem base1_0114_unknowns : base1_0114.unknownList = base1_0114_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0114_leaf : List (Row 11 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 3), 1),
    (.pos (.paircap 4 6), 2), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.impossibleFloor {2, 4} [0, 3, 5, 8]), 2),
    (.pos (.impossibleFloor {3, 5} [0, 4, 6, 9]), 2), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 8]), 1),
    (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 9]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 9]), 1), (.pos (.sees 0 1 [2, 7, 10]), 1),
    (.pos (.sees 0 4 [5, 8, 10]), 1), (.pos (.sees 10 0 [1, 7]), 1), (.pos (.sees 10 2 [3, 8]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0114_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [143], [299], [595], [601], [1156], [1312], [130], [264]]

/-- The masks are those of the entries. -/
theorem base1_0114_leafM_ok : base1_0114_leafM = base1_0114_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_0114_plainE : base1_0114.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0114_inj : Function.Injective base1_0114.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0114_ok : Leaf.okPart base1_0114 [] base1_0114_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0114_chunk0 : Leaf.unkPartM base1_0114_leaf base1_0114_leafM (List.take 32 base1_0114_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0114_chunk1 : Leaf.unkPartM base1_0114_leaf base1_0114_leafM (List.take 32 (List.drop 32 base1_0114_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0114_chunk2 : Leaf.unkPartM base1_0114_leaf base1_0114_leafM (List.take 32 (List.drop 64 base1_0114_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0114_rest : Leaf.restPart base1_0114 base1_0114_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0114_checked : Leaf.check base1_0114 [] base1_0114_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0114) (ok := base1_0114_leaf) (chunks := [(List.take 32 base1_0114_U), (List.take 32 (List.drop 32 base1_0114_U)), (List.take 32 (List.drop 64 base1_0114_U))]) base1_0114_ok rfl ?_ base1_0114_leafM_ok ?_ base1_0114_rest
  · rw [base1_0114_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0114_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0114_chunk1
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0114_chunk2

/-- The labels, the sizes of their classes and the ordered edge total of
representative 115. A private group that is empty is not listed. -/
def base1_0115 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {1, 4, 5}],
   [8, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0115_nz : NeZero base1_0115.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0115_U : List (Fin base1_0115.n × Fin base1_0115.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (4 : Fin 13))]

theorem base1_0115_unknowns : base1_0115.unknownList = base1_0115_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0115_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 2), (.pos (.cap 3), 1),
    (.pos (.cap 4), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1),
    (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 8, 10]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 9, 11]), 1),
    (.pos (.contact 0 1), 2), (.pos (.pair 1 3 (none : Option (Fin 13))), 1), (.pos (.pair 1 4 (none : Option (Fin 13))), 1),
    (.pos (.pair 1 5 (none : Option (Fin 13))), 1), (.pos (.pair 1 6 (none : Option (Fin 13))), 1), (.pos (.sees 0 4 [5, 8, 10, 12]), 1),
    (.pos (.sees 0 5 [6, 9, 11, 12]), 1), (.pos (.sees 1 2 [3, 8, 9]), 1), (.pos (.sees 1 3 [4, 10, 11]), 1),
    (.pos (.sees 1 4 [5, 8, 10, 12]), 1), (.pos (.sees 1 5 [6, 9, 11, 12]), 1), (.pos (.sees 12 2 [3, 8, 9]), 1),
    (.pos (.sees 12 3 [4, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0115_leafM : List (List ℕ) :=
  [[], [], [], [], [], [143], [151], [1337], [2649], [], [], [], [], [], [5408], [6720], [776], [3088], [5408], [6720], [776], [3088]]

/-- The masks are those of the entries. -/
theorem base1_0115_leafM_ok : base1_0115_leafM = base1_0115_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_0115_plainE : base1_0115.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0115_inj : Function.Injective base1_0115.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0115_ok : Leaf.okPart base1_0115 [] base1_0115_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0115_chunk0 : Leaf.unkPartM base1_0115_leaf base1_0115_leafM (List.take 32 base1_0115_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0115_chunk1 : Leaf.unkPartM base1_0115_leaf base1_0115_leafM (List.take 32 (List.drop 32 base1_0115_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0115_chunk2 : Leaf.unkPartM base1_0115_leaf base1_0115_leafM (List.take 32 (List.drop 64 base1_0115_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0115_chunk3 : Leaf.unkPartM base1_0115_leaf base1_0115_leafM (List.take 32 (List.drop 96 base1_0115_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0115_rest : Leaf.restPart base1_0115 base1_0115_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0115_checked : Leaf.check base1_0115 [] base1_0115_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0115) (ok := base1_0115_leaf) (chunks := [(List.take 32 base1_0115_U), (List.take 32 (List.drop 32 base1_0115_U)), (List.take 32 (List.drop 64 base1_0115_U)), (List.take 32 (List.drop 96 base1_0115_U))]) base1_0115_ok rfl ?_ base1_0115_leafM_ok ?_ base1_0115_rest
  · rw [base1_0115_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0115_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0115_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0115_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0115_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 116. A private group that is empty is not listed. -/
def base1_0116 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {2, 3}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 2}],
   [8, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0116_nz : NeZero base1_0116.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0116_U : List (Fin base1_0116.n × Fin base1_0116.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (13 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (13 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (12 : Fin 14))]

theorem base1_0116_unknowns : base1_0116.unknownList = base1_0116_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0116_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 4), 1), (.pos (.paircap 5 6), 1),
    (.pos (.paircap 5 11), 1), (.pos (.paircap 6 10), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1),
    (.pos (.floor {2, 3} [0, 3, 4, 9]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 8, 13]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 10, 11, 12]), 1),
    (.pos (.contact 0 1), 1), (.pos (.pair 1 4 (none : Option (Fin 14))), 1), (.pos (.sees 0 1 [2, 7, 8, 13]), 1),
    (.pos (.sees 4 1 [2, 7, 8, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0116_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [537], [], [7281], [], [], [8580], [8580]]

/-- The masks are those of the entries. -/
theorem base1_0116_leafM_ok : base1_0116_leafM = base1_0116_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_0116_plainE : base1_0116.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0116_inj : Function.Injective base1_0116.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0116_ok : Leaf.okPart base1_0116 [] base1_0116_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0116_chunk0 : Leaf.unkPartM base1_0116_leaf base1_0116_leafM (List.take 32 base1_0116_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0116_chunk1 : Leaf.unkPartM base1_0116_leaf base1_0116_leafM (List.take 32 (List.drop 32 base1_0116_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0116_chunk2 : Leaf.unkPartM base1_0116_leaf base1_0116_leafM (List.take 32 (List.drop 64 base1_0116_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0116_chunk3 : Leaf.unkPartM base1_0116_leaf base1_0116_leafM (List.take 32 (List.drop 96 base1_0116_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0116_chunk4 : Leaf.unkPartM base1_0116_leaf base1_0116_leafM (List.take 32 (List.drop 128 base1_0116_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0116_rest : Leaf.restPart base1_0116 base1_0116_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0116_checked : Leaf.check base1_0116 [] base1_0116_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0116) (ok := base1_0116_leaf) (chunks := [(List.take 32 base1_0116_U), (List.take 32 (List.drop 32 base1_0116_U)), (List.take 32 (List.drop 64 base1_0116_U)), (List.take 32 (List.drop 96 base1_0116_U)), (List.take 32 (List.drop 128 base1_0116_U))]) base1_0116_ok rfl ?_ base1_0116_leafM_ok ?_ base1_0116_rest
  · rw [base1_0116_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0116_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0116_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0116_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0116_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0116_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 117. A private group that is empty is not listed. -/
def base1_0117 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {2, 4}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 2}],
   [8, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 2, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0117_nz : NeZero base1_0117.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0117_U : List (Fin base1_0117.n × Fin base1_0117.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (13 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (13 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (12 : Fin 14))]

theorem base1_0117_unknowns : base1_0117.unknownList = base1_0117_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0117_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 3), 1), (.pos (.cap 4), 1),
    (.pos (.cap 5), 1), (.pos (.cap 6), 1), (.pos (.paircap 4 6), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 3), (.pos (.floor {1, 2} [0, 2, 3, 8]), 1), (.pos (.floor {3, 5} [0, 4, 6, 11]), 1),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 8, 13]), 3), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 9, 10]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11]), 1),
    (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 9, 12]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 10, 11, 12]), 1), (.pos (.contact 0 1), 3),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.pair 1 4 (none : Option (Fin 14))), 1), (.pos (.pair 1 5 (none : Option (Fin 14))), 1),
    (.pos (.pair 1 6 (none : Option (Fin 14))), 1), (.pos (.sees 0 1 [2, 7, 8, 13]), 2), (.pos (.sees 0 4 [5, 9, 10, 12]), 1),
    (.pos (.sees 3 0 [1, 7, 13]), 1), (.pos (.sees 4 1 [2, 7, 8, 13]), 1), (.pos (.sees 5 1 [2, 7, 8, 13]), 1),
    (.pos (.sees 6 1 [2, 7, 8, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0117_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [269], [2129], [], [1593], [2137], [4713], [7281], [], [], [], [], [], [8580], [5664], [8322], [8580], [8580], [8580]]

/-- The masks are those of the entries. -/
theorem base1_0117_leafM_ok : base1_0117_leafM = base1_0117_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_0117_plainE : base1_0117.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0117_inj : Function.Injective base1_0117.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0117_ok : Leaf.okPart base1_0117 [] base1_0117_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0117_chunk0 : Leaf.unkPartM base1_0117_leaf base1_0117_leafM (List.take 32 base1_0117_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0117_chunk1 : Leaf.unkPartM base1_0117_leaf base1_0117_leafM (List.take 32 (List.drop 32 base1_0117_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0117_chunk2 : Leaf.unkPartM base1_0117_leaf base1_0117_leafM (List.take 32 (List.drop 64 base1_0117_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0117_chunk3 : Leaf.unkPartM base1_0117_leaf base1_0117_leafM (List.take 32 (List.drop 96 base1_0117_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0117_chunk4 : Leaf.unkPartM base1_0117_leaf base1_0117_leafM (List.take 32 (List.drop 128 base1_0117_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0117_rest : Leaf.restPart base1_0117 base1_0117_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0117_checked : Leaf.check base1_0117 [] base1_0117_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0117) (ok := base1_0117_leaf) (chunks := [(List.take 32 base1_0117_U), (List.take 32 (List.drop 32 base1_0117_U)), (List.take 32 (List.drop 64 base1_0117_U)), (List.take 32 (List.drop 96 base1_0117_U)), (List.take 32 (List.drop 128 base1_0117_U))]) base1_0117_ok rfl ?_ base1_0117_leafM_ok ?_ base1_0117_rest
  · rw [base1_0117_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0117_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0117_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0117_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0117_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0117_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 118. A private group that is empty is not listed. -/
def base1_0118 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 3}, {2, 3}, {4, 5}, {0, 1, 2}],
   [8, 4, 3, 3, 3, 2, 2, 1, 1, 2, 4, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0118_nz : NeZero base1_0118.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0118_U : List (Fin base1_0118.n × Fin base1_0118.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (8 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (10 : Fin 12)), ((4 : Fin 12), (11 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (9 : Fin 12)), ((5 : Fin 12), (11 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (8 : Fin 12)), ((6 : Fin 12), (9 : Fin 12)), ((6 : Fin 12), (11 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (10 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (3 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (6 : Fin 12)), ((8 : Fin 12), (10 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (5 : Fin 12)), ((9 : Fin 12), (6 : Fin 12)), ((9 : Fin 12), (7 : Fin 12)), ((9 : Fin 12), (10 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (4 : Fin 12)), ((10 : Fin 12), (7 : Fin 12)), ((10 : Fin 12), (8 : Fin 12)), ((10 : Fin 12), (9 : Fin 12)), ((10 : Fin 12), (11 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (4 : Fin 12)), ((11 : Fin 12), (5 : Fin 12)), ((11 : Fin 12), (6 : Fin 12)), ((11 : Fin 12), (10 : Fin 12))]

theorem base1_0118_unknowns : base1_0118.unknownList = base1_0118_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0118_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.paircap 5 6), 2), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.impossibleFloor {2, 3} [0, 3, 4, 9]), 2),
    (.pos (.impossibleFloor {4, 5} [0, 5, 6, 10]), 2), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 11]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 9]), 1),
    (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 10]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 10]), 1), (.pos (.impossibleFloor {0, 1, 2, 3} [0, 1, 2, 3, 4, 7, 8, 9, 11]), 2),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 4), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.nosilent 0 8 2 4), 1), (.pos (.nosilent 0 9 3 4), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0118_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [2191], [797], [1125], [1129], [], [], [], [], [], []]

/-- The masks are those of the entries. -/
theorem base1_0118_leafM_ok : base1_0118_leafM = base1_0118_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_0118_plainE : base1_0118.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0118_inj : Function.Injective base1_0118.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0118_ok : Leaf.okPart base1_0118 [] base1_0118_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0118_chunk0 : Leaf.unkPartM base1_0118_leaf base1_0118_leafM (List.take 32 base1_0118_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0118_chunk1 : Leaf.unkPartM base1_0118_leaf base1_0118_leafM (List.take 32 (List.drop 32 base1_0118_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0118_chunk2 : Leaf.unkPartM base1_0118_leaf base1_0118_leafM (List.take 32 (List.drop 64 base1_0118_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0118_chunk3 : Leaf.unkPartM base1_0118_leaf base1_0118_leafM (List.take 32 (List.drop 96 base1_0118_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0118_rest : Leaf.restPart base1_0118 base1_0118_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0118_checked : Leaf.check base1_0118 [] base1_0118_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0118) (ok := base1_0118_leaf) (chunks := [(List.take 32 base1_0118_U), (List.take 32 (List.drop 32 base1_0118_U)), (List.take 32 (List.drop 64 base1_0118_U)), (List.take 32 (List.drop 96 base1_0118_U))]) base1_0118_ok rfl ?_ base1_0118_leafM_ok ?_ base1_0118_rest
  · rw [base1_0118_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0118_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0118_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0118_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0118_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 119. A private group that is empty is not listed. -/
def base1_0119 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 3}, {2, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 1, 2}],
   [8, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0119_nz : NeZero base1_0119.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0119_U : List (Fin base1_0119.n × Fin base1_0119.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((11 : Fin 14), (13 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (13 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (12 : Fin 14))]

theorem base1_0119_unknowns : base1_0119.unknownList = base1_0119_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0119_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 4), 1), (.pos (.cap 5), 1),
    (.pos (.paircap 5 6), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {1, 3} [0, 2, 4, 8]), 1),
    (.pos (.floor {4, 5} [0, 5, 6, 12]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 9, 10]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 11, 12]), 1),
    (.pos (.contact 0 1), 2), (.pos (.nosilent 0 7 1 2), 1), (.pos (.pair 1 5 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 1 [2, 7, 8, 13]), 1), (.pos (.sees 0 2 [3, 9, 10, 13]), 1), (.pos (.sees 4 0 [1, 7, 13]), 1),
    (.pos (.sees 5 1 [2, 7, 8, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0119_leafM : List (List ℕ) :=
  [[], [], [], [], [], [277], [4193], [1593], [6257], [], [], [], [8580], [9736], [8322], [8580]]

/-- The masks are those of the entries. -/
theorem base1_0119_leafM_ok : base1_0119_leafM = base1_0119_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_0119_plainE : base1_0119.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0119_inj : Function.Injective base1_0119.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0119_ok : Leaf.okPart base1_0119 [] base1_0119_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0119_chunk0 : Leaf.unkPartM base1_0119_leaf base1_0119_leafM (List.take 32 base1_0119_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0119_chunk1 : Leaf.unkPartM base1_0119_leaf base1_0119_leafM (List.take 32 (List.drop 32 base1_0119_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0119_chunk2 : Leaf.unkPartM base1_0119_leaf base1_0119_leafM (List.take 32 (List.drop 64 base1_0119_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0119_chunk3 : Leaf.unkPartM base1_0119_leaf base1_0119_leafM (List.take 32 (List.drop 96 base1_0119_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0119_chunk4 : Leaf.unkPartM base1_0119_leaf base1_0119_leafM (List.take 32 (List.drop 128 base1_0119_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0119_rest : Leaf.restPart base1_0119 base1_0119_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0119_checked : Leaf.check base1_0119 [] base1_0119_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0119) (ok := base1_0119_leaf) (chunks := [(List.take 32 base1_0119_U), (List.take 32 (List.drop 32 base1_0119_U)), (List.take 32 (List.drop 64 base1_0119_U)), (List.take 32 (List.drop 96 base1_0119_U)), (List.take 32 (List.drop 128 base1_0119_U))]) base1_0119_ok rfl ?_ base1_0119_leafM_ok ?_ base1_0119_rest
  · rw [base1_0119_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0119_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0119_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0119_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0119_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0119_chunk4

end Erdos151
