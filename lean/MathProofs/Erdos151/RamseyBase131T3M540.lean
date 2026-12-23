import MathProofs.Erdos151.RamseyClassFast

/-! Representatives 10800 to 10819 of the count triple (7, 19, 37) at 131 edges.
Every representative is a configuration with one leaf whose certificate the kernel
checks in parts: the entries, the unknowns in chunks (by the values of their positions and
the bit masks of their lists), and the remaining conditions. The unknowns are listed once;
the chunks are cuts of that list. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
representative 10800. A private group that is empty is not listed. -/
def base3_10800 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 3}, {2, 4}, {2, 5}, {3, 5}, {4, 5}, {0, 1, 4}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_10800_nz : NeZero base3_10800.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_10800_U : List (Fin base3_10800.n × Fin base3_10800.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (8 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (1 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (13 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (6 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (11 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15))]

theorem base3_10800_unknowns : base3_10800.unknownList = base3_10800_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_10800_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 3), 1), (.pos (.cap 4), 2),
    (.pos (.floor {0, 3} [0, 1, 4, 7]), 2), (.pos (.floor {1, 2} [0, 2, 3]), 1), (.pos (.floor {1, 3} [0, 2, 4, 8]), 2),
    (.pos (.floor {2, 4} [0, 3, 5, 9]), 1), (.pos (.floor {3, 5} [0, 4, 6, 11]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 11]), 1),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 2),
    (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 4), 2), (.pos (.nosilent 0 8 2 4), 2),
    (.pos (.pair 3 4 (none : Option (Fin 15))), 2), (.pos (.sees 0 4 [5, 9, 12, 13, 14]), 2), (.pos (.sees 0 5 [6, 10, 11, 12, 14]), 2),
    (.pos (.sees 3 0 [1, 7, 13]), 1), (.pos (.sees 4 4 [5, 9, 12, 13, 14]), 2), (.pos (.sees 12 2 [3, 9, 10]), 1),
    (.pos (.sees 14 2 [3, 9, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_10800_leafM : List (List ℕ) :=
  [[], [], [], [147], [13], [277], [553], [2129], [3161], [], [], [], [], [], [], [], [29216], [23616], [8322], [29216], [1544], [1544]]

/-- The masks are those of the entries. -/
theorem base3_10800_leafM_ok : base3_10800_leafM = base3_10800_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_10800_plainE : base3_10800.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_10800_inj : Function.Injective base3_10800.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_10800_ok : Leaf.okPart base3_10800 [] base3_10800_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_10800_chunk0 : Leaf.unkPartM base3_10800_leaf base3_10800_leafM (List.take 32 base3_10800_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_10800_chunk1 : Leaf.unkPartM base3_10800_leaf base3_10800_leafM (List.take 32 (List.drop 32 base3_10800_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_10800_chunk2 : Leaf.unkPartM base3_10800_leaf base3_10800_leafM (List.take 32 (List.drop 64 base3_10800_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_10800_chunk3 : Leaf.unkPartM base3_10800_leaf base3_10800_leafM (List.take 32 (List.drop 96 base3_10800_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_10800_chunk4 : Leaf.unkPartM base3_10800_leaf base3_10800_leafM (List.take 32 (List.drop 128 base3_10800_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_10800_rest : Leaf.restPart base3_10800 base3_10800_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_10800_checked : Leaf.check base3_10800 [] base3_10800_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_10800) (ok := base3_10800_leaf) (chunks := [(List.take 32 base3_10800_U), (List.take 32 (List.drop 32 base3_10800_U)), (List.take 32 (List.drop 64 base3_10800_U)), (List.take 32 (List.drop 96 base3_10800_U)), (List.take 32 (List.drop 128 base3_10800_U))]) base3_10800_ok rfl ?_ base3_10800_leafM_ok ?_ base3_10800_rest
  · rw [base3_10800_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10800_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10800_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10800_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10800_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_10800_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 10801. A private group that is empty is not listed. -/
def base3_10801 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 3}, {2, 4}, {2, 5}, {4, 5}, {0, 1, 4}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_10801_nz : NeZero base3_10801.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_10801_U : List (Fin base3_10801.n × Fin base3_10801.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14))]

theorem base3_10801_unknowns : base3_10801.unknownList = base3_10801_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_10801_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 8), (.pos (.cap 3), 1), (.pos (.cap 4), 4),
    (.pos (.paircap 5 6), 4), (.pos (.floor {0, 2} [0, 1, 3]), 1), (.pos (.floor {0, 3} [0, 1, 4, 7]), 4),
    (.pos (.floor {1, 2} [0, 2, 3]), 1), (.pos (.floor {1, 3} [0, 2, 4, 8]), 4), (.pos (.floor {2, 4} [0, 3, 5, 9]), 1),
    (.pos (.floor {2, 5} [0, 3, 6, 10]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 11, 13]), 4), (.pos (.contact 0 1), 3),
    (.pos (.contact 0 2), 3), (.pos (.contact 0 3), 5), (.pos (.contact 0 6), 2),
    (.pos (.nosilent 0 7 1 4), 4), (.pos (.nosilent 0 8 2 4), 4), (.pos (.sees 0 4 [5, 9, 11, 12, 13]), 3),
    (.pos (.sees 0 5 [6, 10, 11, 13]), 1), (.pos (.sees 3 3 [4, 7, 8, 13]), 1), (.pos (.sees 4 2 [3, 9, 10]), 4),
    (.pos (.sees 11 2 [3, 9, 10]), 1), (.pos (.sees 12 3 [4, 7, 8, 13]), 4)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_10801_leafM : List (List ℕ) :=
  [[], [], [], [], [11], [147], [13], [277], [553], [1097], [10353], [], [], [], [], [], [], [14880], [11328], [8592], [1544], [1544], [8592]]

/-- The masks are those of the entries. -/
theorem base3_10801_leafM_ok : base3_10801_leafM = base3_10801_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_10801_plainE : base3_10801.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_10801_inj : Function.Injective base3_10801.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_10801_ok : Leaf.okPart base3_10801 [] base3_10801_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_10801_chunk0 : Leaf.unkPartM base3_10801_leaf base3_10801_leafM (List.take 32 base3_10801_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_10801_chunk1 : Leaf.unkPartM base3_10801_leaf base3_10801_leafM (List.take 32 (List.drop 32 base3_10801_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_10801_chunk2 : Leaf.unkPartM base3_10801_leaf base3_10801_leafM (List.take 32 (List.drop 64 base3_10801_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_10801_chunk3 : Leaf.unkPartM base3_10801_leaf base3_10801_leafM (List.take 32 (List.drop 96 base3_10801_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_10801_rest : Leaf.restPart base3_10801 base3_10801_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_10801_checked : Leaf.check base3_10801 [] base3_10801_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_10801) (ok := base3_10801_leaf) (chunks := [(List.take 32 base3_10801_U), (List.take 32 (List.drop 32 base3_10801_U)), (List.take 32 (List.drop 64 base3_10801_U)), (List.take 32 (List.drop 96 base3_10801_U))]) base3_10801_ok rfl ?_ base3_10801_leafM_ok ?_ base3_10801_rest
  · rw [base3_10801_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10801_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10801_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10801_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_10801_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 10802. A private group that is empty is not listed. -/
def base3_10802 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 3}, {2, 5}, {3, 4}, {4, 5}, {0, 1, 4}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 2, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_10802_nz : NeZero base3_10802.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_10802_U : List (Fin base3_10802.n × Fin base3_10802.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14))]

theorem base3_10802_unknowns : base3_10802.unknownList = base3_10802_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_10802_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 4), 1), (.pos (.paircap 3 6), 1),
    (.pos (.floor {0, 3} [0, 1, 4, 7]), 1), (.pos (.floor {1, 3} [0, 2, 4, 8]), 1), (.pos (.floor {2, 5} [0, 3, 6, 9]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 10]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 4), 1), (.pos (.nosilent 0 8 2 4), 1),
    (.pos (.pair 3 4 (none : Option (Fin 14))), 1), (.pos (.sees 0 4 [5, 10, 11, 12, 13]), 1), (.pos (.sees 0 5 [6, 9, 11, 13]), 1),
    (.pos (.sees 4 5 [6, 9, 11, 13]), 1), (.pos (.sees 12 3 [4, 7, 8, 10, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_10802_leafM : List (List ℕ) :=
  [[], [], [], [147], [277], [585], [1073], [], [], [], [], [], [], [15392], [10816], [10816], [9616]]

/-- The masks are those of the entries. -/
theorem base3_10802_leafM_ok : base3_10802_leafM = base3_10802_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_10802_plainE : base3_10802.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_10802_inj : Function.Injective base3_10802.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_10802_ok : Leaf.okPart base3_10802 [] base3_10802_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_10802_chunk0 : Leaf.unkPartM base3_10802_leaf base3_10802_leafM (List.take 32 base3_10802_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_10802_chunk1 : Leaf.unkPartM base3_10802_leaf base3_10802_leafM (List.take 32 (List.drop 32 base3_10802_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_10802_chunk2 : Leaf.unkPartM base3_10802_leaf base3_10802_leafM (List.take 32 (List.drop 64 base3_10802_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_10802_chunk3 : Leaf.unkPartM base3_10802_leaf base3_10802_leafM (List.take 32 (List.drop 96 base3_10802_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_10802_rest : Leaf.restPart base3_10802 base3_10802_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_10802_checked : Leaf.check base3_10802 [] base3_10802_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_10802) (ok := base3_10802_leaf) (chunks := [(List.take 32 base3_10802_U), (List.take 32 (List.drop 32 base3_10802_U)), (List.take 32 (List.drop 64 base3_10802_U)), (List.take 32 (List.drop 96 base3_10802_U))]) base3_10802_ok rfl ?_ base3_10802_leafM_ok ?_ base3_10802_rest
  · rw [base3_10802_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10802_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10802_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10802_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_10802_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 10803. A private group that is empty is not listed. -/
def base3_10803 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 3}, {2, 5}, {4, 5}, {0, 1, 4}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 2, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_10803_nz : NeZero base3_10803.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_10803_U : List (Fin base3_10803.n × Fin base3_10803.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (6 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13))]

theorem base3_10803_unknowns : base3_10803.unknownList = base3_10803_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_10803_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 7), (.pos (.cap 4), 2), (.pos (.cap 6), 3),
    (.pos (.paircap 3 6), 4), (.pos (.floor {0, 3} [0, 1, 4, 7]), 2), (.pos (.floor {1, 3} [0, 2, 4, 8]), 2),
    (.pos (.floor {2, 5} [0, 3, 6, 9]), 7), (.pos (.floor {3, 5} [0, 4, 6]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 10, 12]), 2),
    (.pos (.contact 0 1), 5), (.pos (.contact 0 2), 5), (.pos (.contact 0 4), 2),
    (.pos (.nosilent 0 7 1 4), 5), (.pos (.pair 1 6 (none : Option (Fin 13))), 2), (.pos (.nosilent 0 8 2 4), 5),
    (.pos (.pair 2 6 (none : Option (Fin 13))), 2), (.pos (.sees 0 4 [5, 10, 11, 12]), 5), (.pos (.sees 4 2 [3, 9]), 2),
    (.pos (.sees 6 0 [1, 7, 11]), 1), (.pos (.sees 6 1 [2, 8, 11]), 1), (.pos (.sees 6 3 [4, 7, 8, 12]), 2),
    (.pos (.sees 6 4 [5, 10, 11, 12]), 1), (.pos (.sees 11 3 [4, 7, 8, 12]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_10803_leafM : List (List ℕ) :=
  [[], [], [], [], [147], [277], [585], [81], [5233], [], [], [], [], [], [], [], [7200], [520], [2178], [2308], [4496], [7200], [4496]]

/-- The masks are those of the entries. -/
theorem base3_10803_leafM_ok : base3_10803_leafM = base3_10803_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_10803_plainE : base3_10803.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_10803_inj : Function.Injective base3_10803.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_10803_ok : Leaf.okPart base3_10803 [] base3_10803_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_10803_chunk0 : Leaf.unkPartM base3_10803_leaf base3_10803_leafM (List.take 32 base3_10803_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_10803_chunk1 : Leaf.unkPartM base3_10803_leaf base3_10803_leafM (List.take 32 (List.drop 32 base3_10803_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_10803_chunk2 : Leaf.unkPartM base3_10803_leaf base3_10803_leafM (List.take 32 (List.drop 64 base3_10803_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_10803_chunk3 : Leaf.unkPartM base3_10803_leaf base3_10803_leafM (List.take 32 (List.drop 96 base3_10803_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_10803_rest : Leaf.restPart base3_10803 base3_10803_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_10803_checked : Leaf.check base3_10803 [] base3_10803_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_10803) (ok := base3_10803_leaf) (chunks := [(List.take 32 base3_10803_U), (List.take 32 (List.drop 32 base3_10803_U)), (List.take 32 (List.drop 64 base3_10803_U)), (List.take 32 (List.drop 96 base3_10803_U))]) base3_10803_ok rfl ?_ base3_10803_leafM_ok ?_ base3_10803_rest
  · rw [base3_10803_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10803_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10803_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10803_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_10803_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 10804. A private group that is empty is not listed. -/
def base3_10804 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 4}, {2, 5}, {3, 5}, {0, 1, 4}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 2, 2, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_10804_nz : NeZero base3_10804.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_10804_U : List (Fin base3_10804.n × Fin base3_10804.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (6 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13))]

theorem base3_10804_unknowns : base3_10804.unknownList = base3_10804_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_10804_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 1), 1), (.pos (.paircap 2 5), 1),
    (.pos (.floor {0, 3} [0, 1, 4, 7]), 1), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 8, 11]), 1), (.pos (.contact 0 3), 1),
    (.pos (.pair 1 3 (none : Option (Fin 13))), 1), (.pos (.sees 0 5 [6, 9, 10, 12]), 1), (.pos (.sees 1 5 [6, 9, 10, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_10804_leafM : List (List ℕ) :=
  [[], [], [], [147], [2343], [], [], [5696], [5696]]

/-- The masks are those of the entries. -/
theorem base3_10804_leafM_ok : base3_10804_leafM = base3_10804_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_10804_plainE : base3_10804.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_10804_inj : Function.Injective base3_10804.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_10804_ok : Leaf.okPart base3_10804 [] base3_10804_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_10804_chunk0 : Leaf.unkPartM base3_10804_leaf base3_10804_leafM (List.take 32 base3_10804_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_10804_chunk1 : Leaf.unkPartM base3_10804_leaf base3_10804_leafM (List.take 32 (List.drop 32 base3_10804_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_10804_chunk2 : Leaf.unkPartM base3_10804_leaf base3_10804_leafM (List.take 32 (List.drop 64 base3_10804_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_10804_chunk3 : Leaf.unkPartM base3_10804_leaf base3_10804_leafM (List.take 32 (List.drop 96 base3_10804_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_10804_rest : Leaf.restPart base3_10804 base3_10804_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_10804_checked : Leaf.check base3_10804 [] base3_10804_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_10804) (ok := base3_10804_leaf) (chunks := [(List.take 32 base3_10804_U), (List.take 32 (List.drop 32 base3_10804_U)), (List.take 32 (List.drop 64 base3_10804_U)), (List.take 32 (List.drop 96 base3_10804_U))]) base3_10804_ok rfl ?_ base3_10804_leafM_ok ?_ base3_10804_rest
  · rw [base3_10804_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10804_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10804_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10804_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_10804_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 10805. A private group that is empty is not listed. -/
def base3_10805 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 4}, {1, 5}, {2, 3}, {2, 5}, {4, 5}, {0, 1, 4}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_10805_nz : NeZero base3_10805.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_10805_U : List (Fin base3_10805.n × Fin base3_10805.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (8 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (8 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (1 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (7 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (13 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (6 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (11 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15))]

theorem base3_10805_unknowns : base3_10805.unknownList = base3_10805_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_10805_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 3), 1), (.pos (.floor {0, 1} [0, 1, 2]), 1), (.pos (.floor {0, 2} [0, 1, 3]), 1),
    (.pos (.floor {1, 2} [0, 2, 3]), 1), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 8, 13]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7, 10]), 1),
    (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 9, 11]), 1), (.pos (.contact 0 4), 2), (.pos (.contact 0 6), 1),
    (.pos (.nosilent 0 7 1 4), 2), (.pos (.nosilent 0 10 3 4), 2), (.pos (.sees 0 4 [5, 8, 12, 13, 14]), 2),
    (.pos (.sees 0 5 [6, 9, 11, 12, 14]), 1), (.pos (.sees 1 5 [6, 9, 11, 12, 14]), 1), (.pos (.sees 2 3 [4, 7, 10, 14]), 1),
    (.pos (.sees 3 4 [5, 8, 12, 13, 14]), 1), (.pos (.sees 12 1 [2, 8, 9, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_10805_leafM : List (List ℕ) :=
  [[], [], [], [], [7], [11], [13], [8487], [1179], [2637], [], [], [], [], [28960], [23104], [23104], [17552], [28960], [8964]]

/-- The masks are those of the entries. -/
theorem base3_10805_leafM_ok : base3_10805_leafM = base3_10805_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_10805_plainE : base3_10805.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_10805_inj : Function.Injective base3_10805.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_10805_ok : Leaf.okPart base3_10805 [] base3_10805_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_10805_chunk0 : Leaf.unkPartM base3_10805_leaf base3_10805_leafM (List.take 32 base3_10805_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_10805_chunk1 : Leaf.unkPartM base3_10805_leaf base3_10805_leafM (List.take 32 (List.drop 32 base3_10805_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_10805_chunk2 : Leaf.unkPartM base3_10805_leaf base3_10805_leafM (List.take 32 (List.drop 64 base3_10805_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_10805_chunk3 : Leaf.unkPartM base3_10805_leaf base3_10805_leafM (List.take 32 (List.drop 96 base3_10805_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_10805_chunk4 : Leaf.unkPartM base3_10805_leaf base3_10805_leafM (List.take 32 (List.drop 128 base3_10805_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_10805_rest : Leaf.restPart base3_10805 base3_10805_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_10805_checked : Leaf.check base3_10805 [] base3_10805_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_10805) (ok := base3_10805_leaf) (chunks := [(List.take 32 base3_10805_U), (List.take 32 (List.drop 32 base3_10805_U)), (List.take 32 (List.drop 64 base3_10805_U)), (List.take 32 (List.drop 96 base3_10805_U)), (List.take 32 (List.drop 128 base3_10805_U))]) base3_10805_ok rfl ?_ base3_10805_leafM_ok ?_ base3_10805_rest
  · rw [base3_10805_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10805_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10805_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10805_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10805_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_10805_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 10806. A private group that is empty is not listed. -/
def base3_10806 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 4}, {1, 5}, {2, 4}, {2, 5}, {3, 5}, {0, 1, 4}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_10806_nz : NeZero base3_10806.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_10806_U : List (Fin base3_10806.n × Fin base3_10806.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (8 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (8 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (1 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (7 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (13 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (13 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (6 : Fin 15)), ((13 : Fin 15), (11 : Fin 15)), ((13 : Fin 15), (12 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15))]

theorem base3_10806_unknowns : base3_10806.unknownList = base3_10806_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_10806_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 14), 1), (.pos (.floor {0} [0, 1]), 1),
    (.pos (.floor {3} [0, 4]), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 7 1 4), 1), (.pos (.sees 0 4 [5, 8, 10, 13, 14]), 1), (.pos (.sees 0 5 [6, 9, 11, 12, 14]), 1),
    (.pos (.sees 14 0 [1, 7, 13]), 1), (.pos (.sees 14 1 [2, 8, 9, 13]), 1), (.pos (.sees 14 2 [3, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_10806_leafM : List (List ℕ) :=
  [[], [], [3], [17], [], [], [], [25888], [23104], [8322], [8964], [3080]]

/-- The masks are those of the entries. -/
theorem base3_10806_leafM_ok : base3_10806_leafM = base3_10806_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_10806_plainE : base3_10806.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_10806_inj : Function.Injective base3_10806.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_10806_ok : Leaf.okPart base3_10806 [] base3_10806_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_10806_chunk0 : Leaf.unkPartM base3_10806_leaf base3_10806_leafM (List.take 32 base3_10806_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_10806_chunk1 : Leaf.unkPartM base3_10806_leaf base3_10806_leafM (List.take 32 (List.drop 32 base3_10806_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_10806_chunk2 : Leaf.unkPartM base3_10806_leaf base3_10806_leafM (List.take 32 (List.drop 64 base3_10806_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_10806_chunk3 : Leaf.unkPartM base3_10806_leaf base3_10806_leafM (List.take 32 (List.drop 96 base3_10806_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_10806_chunk4 : Leaf.unkPartM base3_10806_leaf base3_10806_leafM (List.take 32 (List.drop 128 base3_10806_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_10806_rest : Leaf.restPart base3_10806 base3_10806_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_10806_checked : Leaf.check base3_10806 [] base3_10806_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_10806) (ok := base3_10806_leaf) (chunks := [(List.take 32 base3_10806_U), (List.take 32 (List.drop 32 base3_10806_U)), (List.take 32 (List.drop 64 base3_10806_U)), (List.take 32 (List.drop 96 base3_10806_U)), (List.take 32 (List.drop 128 base3_10806_U))]) base3_10806_ok rfl ?_ base3_10806_leafM_ok ?_ base3_10806_rest
  · rw [base3_10806_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10806_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10806_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10806_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10806_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_10806_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 10807. A private group that is empty is not listed. -/
def base3_10807 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 4}, {1, 5}, {2, 5}, {3, 4}, {0, 1, 4}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 2, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_10807_nz : NeZero base3_10807.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_10807_U : List (Fin base3_10807.n × Fin base3_10807.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14))]

theorem base3_10807_unknowns : base3_10807.unknownList = base3_10807_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_10807_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 6), 2), (.pos (.floor {1, 5} [0, 2, 6, 9]), 2),
    (.pos (.floor {2, 5} [0, 3, 6, 10]), 2), (.pos (.contact 0 1), 2), (.pos (.contact 0 4), 2),
    (.pos (.nosilent 0 7 1 4), 2), (.pos (.pair 1 6 (none : Option (Fin 14))), 1), (.pos (.pair 4 6 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 4 [5, 8, 11, 12, 13]), 2), (.pos (.sees 6 0 [1, 7, 12]), 1), (.pos (.sees 6 3 [4, 7, 11, 13]), 1),
    (.pos (.sees 6 4 [5, 8, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_10807_leafM : List (List ℕ) :=
  [[], [], [581], [1097], [], [], [], [], [], [14624], [4226], [10384], [14624]]

/-- The masks are those of the entries. -/
theorem base3_10807_leafM_ok : base3_10807_leafM = base3_10807_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_10807_plainE : base3_10807.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_10807_inj : Function.Injective base3_10807.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_10807_ok : Leaf.okPart base3_10807 [] base3_10807_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_10807_chunk0 : Leaf.unkPartM base3_10807_leaf base3_10807_leafM (List.take 32 base3_10807_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_10807_chunk1 : Leaf.unkPartM base3_10807_leaf base3_10807_leafM (List.take 32 (List.drop 32 base3_10807_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_10807_chunk2 : Leaf.unkPartM base3_10807_leaf base3_10807_leafM (List.take 32 (List.drop 64 base3_10807_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_10807_chunk3 : Leaf.unkPartM base3_10807_leaf base3_10807_leafM (List.take 32 (List.drop 96 base3_10807_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_10807_rest : Leaf.restPart base3_10807 base3_10807_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_10807_checked : Leaf.check base3_10807 [] base3_10807_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_10807) (ok := base3_10807_leaf) (chunks := [(List.take 32 base3_10807_U), (List.take 32 (List.drop 32 base3_10807_U)), (List.take 32 (List.drop 64 base3_10807_U)), (List.take 32 (List.drop 96 base3_10807_U))]) base3_10807_ok rfl ?_ base3_10807_leafM_ok ?_ base3_10807_rest
  · rw [base3_10807_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10807_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10807_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10807_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_10807_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 10808. A private group that is empty is not listed. -/
def base3_10808 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 4}, {2, 3}, {2, 5}, {4, 5}, {0, 1, 4}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 2, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_10808_nz : NeZero base3_10808.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_10808_U : List (Fin base3_10808.n × Fin base3_10808.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14))]

theorem base3_10808_unknowns : base3_10808.unknownList = base3_10808_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_10808_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 3), 1), (.pos (.floor {2, 3} [0, 3, 4, 9]), 1),
    (.pos (.floor {2, 5} [0, 3, 6, 10]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.pair 1 3 (none : Option (Fin 14))), 1), (.pos (.nosilent 0 7 1 4), 1), (.pos (.pair 2 3 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 4 [5, 8, 11, 12, 13]), 1), (.pos (.sees 3 4 [5, 8, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_10808_leafM : List (List ℕ) :=
  [[], [], [537], [1097], [], [], [], [], [], [14624], [14624]]

/-- The masks are those of the entries. -/
theorem base3_10808_leafM_ok : base3_10808_leafM = base3_10808_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_10808_plainE : base3_10808.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_10808_inj : Function.Injective base3_10808.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_10808_ok : Leaf.okPart base3_10808 [] base3_10808_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_10808_chunk0 : Leaf.unkPartM base3_10808_leaf base3_10808_leafM (List.take 32 base3_10808_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_10808_chunk1 : Leaf.unkPartM base3_10808_leaf base3_10808_leafM (List.take 32 (List.drop 32 base3_10808_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_10808_chunk2 : Leaf.unkPartM base3_10808_leaf base3_10808_leafM (List.take 32 (List.drop 64 base3_10808_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_10808_chunk3 : Leaf.unkPartM base3_10808_leaf base3_10808_leafM (List.take 32 (List.drop 96 base3_10808_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_10808_rest : Leaf.restPart base3_10808 base3_10808_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_10808_checked : Leaf.check base3_10808 [] base3_10808_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_10808) (ok := base3_10808_leaf) (chunks := [(List.take 32 base3_10808_U), (List.take 32 (List.drop 32 base3_10808_U)), (List.take 32 (List.drop 64 base3_10808_U)), (List.take 32 (List.drop 96 base3_10808_U))]) base3_10808_ok rfl ?_ base3_10808_leafM_ok ?_ base3_10808_rest
  · rw [base3_10808_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10808_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10808_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10808_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_10808_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 10809. A private group that is empty is not listed. -/
def base3_10809 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 4}, {2, 3}, {2, 5}, {3, 5}, {4, 5}, {0, 1, 4}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_10809_nz : NeZero base3_10809.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_10809_U : List (Fin base3_10809.n × Fin base3_10809.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (8 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (8 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (1 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (7 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (13 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (6 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (11 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15))]

theorem base3_10809_unknowns : base3_10809.unknownList = base3_10809_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_10809_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 3), 1), (.pos (.cap 4), 2),
    (.pos (.paircap 6 9), 1), (.pos (.floor {0, 2} [0, 1, 3]), 1), (.pos (.floor {0, 3} [0, 1, 4, 7]), 2),
    (.pos (.floor {1, 2} [0, 2, 3]), 1), (.pos (.floor {2, 3} [0, 3, 4, 9]), 2), (.pos (.floor {3, 5} [0, 4, 6, 11]), 1),
    (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 9, 10, 11]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 3),
    (.pos (.contact 0 6), 2), (.pos (.nosilent 0 7 1 4), 2), (.pos (.pair 2 4 (none : Option (Fin 15))), 2),
    (.pos (.nosilent 0 9 3 4), 1), (.pos (.sees 0 4 [5, 8, 12, 13, 14]), 4), (.pos (.sees 3 4 [5, 8, 12, 13, 14]), 1),
    (.pos (.sees 4 4 [5, 8, 12, 13, 14]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_10809_leafM : List (List ℕ) :=
  [[], [], [], [], [11], [147], [13], [537], [2129], [3673], [], [], [], [], [], [], [28960], [28960], [28960]]

/-- The masks are those of the entries. -/
theorem base3_10809_leafM_ok : base3_10809_leafM = base3_10809_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_10809_plainE : base3_10809.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_10809_inj : Function.Injective base3_10809.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_10809_ok : Leaf.okPart base3_10809 [] base3_10809_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_10809_chunk0 : Leaf.unkPartM base3_10809_leaf base3_10809_leafM (List.take 32 base3_10809_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_10809_chunk1 : Leaf.unkPartM base3_10809_leaf base3_10809_leafM (List.take 32 (List.drop 32 base3_10809_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_10809_chunk2 : Leaf.unkPartM base3_10809_leaf base3_10809_leafM (List.take 32 (List.drop 64 base3_10809_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_10809_chunk3 : Leaf.unkPartM base3_10809_leaf base3_10809_leafM (List.take 32 (List.drop 96 base3_10809_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_10809_chunk4 : Leaf.unkPartM base3_10809_leaf base3_10809_leafM (List.take 32 (List.drop 128 base3_10809_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_10809_rest : Leaf.restPart base3_10809 base3_10809_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_10809_checked : Leaf.check base3_10809 [] base3_10809_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_10809) (ok := base3_10809_leaf) (chunks := [(List.take 32 base3_10809_U), (List.take 32 (List.drop 32 base3_10809_U)), (List.take 32 (List.drop 64 base3_10809_U)), (List.take 32 (List.drop 96 base3_10809_U)), (List.take 32 (List.drop 128 base3_10809_U))]) base3_10809_ok rfl ?_ base3_10809_leafM_ok ?_ base3_10809_rest
  · rw [base3_10809_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10809_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10809_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10809_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10809_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_10809_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 10810. A private group that is empty is not listed. -/
def base3_10810 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 4}, {2, 3}, {2, 5}, {4, 5}, {0, 1, 4}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_10810_nz : NeZero base3_10810.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_10810_U : List (Fin base3_10810.n × Fin base3_10810.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14))]

theorem base3_10810_unknowns : base3_10810.unknownList = base3_10810_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_10810_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 6), (.pos (.cap 1), 1), (.pos (.cap 3), 1),
    (.pos (.cap 4), 2), (.pos (.cap 5), 1), (.pos (.paircap 5 6), 1),
    (.pos (.paircap 7 10), 2), (.pos (.floor {0, 2} [0, 1, 3]), 1), (.pos (.floor {0, 3} [0, 1, 4, 7]), 2),
    (.pos (.floor {1, 2} [0, 2, 3]), 1), (.pos (.floor {2, 3} [0, 3, 4, 9]), 2), (.pos (.floor {2, 5} [0, 3, 6, 10]), 1),
    (.pos (.floor {3, 4} [0, 4, 5]), 1), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 8, 12]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7, 9]), 1),
    (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 11, 13]), 2), (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 4),
    (.pos (.contact 0 3), 1), (.pos (.contact 0 6), 2), (.pos (.nosilent 0 7 1 4), 3),
    (.pos (.nosilent 0 9 3 4), 3), (.pos (.sees 0 4 [5, 8, 11, 12, 13]), 3), (.pos (.sees 0 5 [6, 10, 11, 13]), 1),
    (.pos (.sees 1 5 [6, 10, 11, 13]), 1), (.pos (.sees 3 4 [5, 8, 11, 12, 13]), 1), (.pos (.sees 4 1 [2, 8, 12]), 2),
    (.pos (.sees 5 0 [1, 7, 12]), 1), (.pos (.sees 5 2 [3, 9, 10]), 1), (.pos (.sees 10 3 [4, 7, 9, 13]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_10810_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [11], [147], [13], [537], [1097], [49], [4391], [667], [10353], [], [], [], [], [], [], [14624], [11328], [11328], [14624], [4356], [4226], [1544], [8848]]

/-- The masks are those of the entries. -/
theorem base3_10810_leafM_ok : base3_10810_leafM = base3_10810_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_10810_plainE : base3_10810.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_10810_inj : Function.Injective base3_10810.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_10810_ok : Leaf.okPart base3_10810 [] base3_10810_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_10810_chunk0 : Leaf.unkPartM base3_10810_leaf base3_10810_leafM (List.take 32 base3_10810_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_10810_chunk1 : Leaf.unkPartM base3_10810_leaf base3_10810_leafM (List.take 32 (List.drop 32 base3_10810_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_10810_chunk2 : Leaf.unkPartM base3_10810_leaf base3_10810_leafM (List.take 32 (List.drop 64 base3_10810_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_10810_chunk3 : Leaf.unkPartM base3_10810_leaf base3_10810_leafM (List.take 32 (List.drop 96 base3_10810_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_10810_rest : Leaf.restPart base3_10810 base3_10810_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_10810_checked : Leaf.check base3_10810 [] base3_10810_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_10810) (ok := base3_10810_leaf) (chunks := [(List.take 32 base3_10810_U), (List.take 32 (List.drop 32 base3_10810_U)), (List.take 32 (List.drop 64 base3_10810_U)), (List.take 32 (List.drop 96 base3_10810_U))]) base3_10810_ok rfl ?_ base3_10810_leafM_ok ?_ base3_10810_rest
  · rw [base3_10810_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10810_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10810_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10810_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_10810_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 10811. A private group that is empty is not listed. -/
def base3_10811 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 4}, {2, 4}, {2, 5}, {3, 5}, {0, 1, 4}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 2, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_10811_nz : NeZero base3_10811.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_10811_U : List (Fin base3_10811.n × Fin base3_10811.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14))]

theorem base3_10811_unknowns : base3_10811.unknownList = base3_10811_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_10811_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 6), 1), (.pos (.floor {2, 5} [0, 3, 6, 10]), 1),
    (.pos (.floor {3, 5} [0, 4, 6, 11]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 4), 1), (.pos (.pair 1 6 (none : Option (Fin 14))), 1), (.pos (.pair 2 6 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 4 [5, 8, 9, 12, 13]), 1), (.pos (.sees 6 4 [5, 8, 9, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_10811_leafM : List (List ℕ) :=
  [[], [], [1097], [2129], [], [], [], [], [], [13088], [13088]]

/-- The masks are those of the entries. -/
theorem base3_10811_leafM_ok : base3_10811_leafM = base3_10811_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_10811_plainE : base3_10811.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_10811_inj : Function.Injective base3_10811.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_10811_ok : Leaf.okPart base3_10811 [] base3_10811_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_10811_chunk0 : Leaf.unkPartM base3_10811_leaf base3_10811_leafM (List.take 32 base3_10811_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_10811_chunk1 : Leaf.unkPartM base3_10811_leaf base3_10811_leafM (List.take 32 (List.drop 32 base3_10811_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_10811_chunk2 : Leaf.unkPartM base3_10811_leaf base3_10811_leafM (List.take 32 (List.drop 64 base3_10811_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_10811_chunk3 : Leaf.unkPartM base3_10811_leaf base3_10811_leafM (List.take 32 (List.drop 96 base3_10811_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_10811_rest : Leaf.restPart base3_10811 base3_10811_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_10811_checked : Leaf.check base3_10811 [] base3_10811_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_10811) (ok := base3_10811_leaf) (chunks := [(List.take 32 base3_10811_U), (List.take 32 (List.drop 32 base3_10811_U)), (List.take 32 (List.drop 64 base3_10811_U)), (List.take 32 (List.drop 96 base3_10811_U))]) base3_10811_ok rfl ?_ base3_10811_leafM_ok ?_ base3_10811_rest
  · rw [base3_10811_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10811_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10811_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10811_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_10811_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 10812. A private group that is empty is not listed. -/
def base3_10812 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 4}, {2, 4}, {2, 5}, {3, 5}, {0, 1, 4}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_10812_nz : NeZero base3_10812.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_10812_U : List (Fin base3_10812.n × Fin base3_10812.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14))]

theorem base3_10812_unknowns : base3_10812.unknownList = base3_10812_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_10812_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 4), 1), (.pos (.floor {0, 3} [0, 1, 4, 7]), 1),
    (.pos (.floor {3, 5} [0, 4, 6, 11]), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.pair 2 4 (none : Option (Fin 14))), 1), (.pos (.pair 3 4 (none : Option (Fin 14))), 1), (.pos (.sees 0 4 [5, 8, 9, 12, 13]), 1),
    (.pos (.sees 4 4 [5, 8, 9, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_10812_leafM : List (List ℕ) :=
  [[], [], [147], [2129], [], [], [], [], [13088], [13088]]

/-- The masks are those of the entries. -/
theorem base3_10812_leafM_ok : base3_10812_leafM = base3_10812_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_10812_plainE : base3_10812.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_10812_inj : Function.Injective base3_10812.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_10812_ok : Leaf.okPart base3_10812 [] base3_10812_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_10812_chunk0 : Leaf.unkPartM base3_10812_leaf base3_10812_leafM (List.take 32 base3_10812_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_10812_chunk1 : Leaf.unkPartM base3_10812_leaf base3_10812_leafM (List.take 32 (List.drop 32 base3_10812_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_10812_chunk2 : Leaf.unkPartM base3_10812_leaf base3_10812_leafM (List.take 32 (List.drop 64 base3_10812_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_10812_chunk3 : Leaf.unkPartM base3_10812_leaf base3_10812_leafM (List.take 32 (List.drop 96 base3_10812_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_10812_rest : Leaf.restPart base3_10812 base3_10812_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_10812_checked : Leaf.check base3_10812 [] base3_10812_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_10812) (ok := base3_10812_leaf) (chunks := [(List.take 32 base3_10812_U), (List.take 32 (List.drop 32 base3_10812_U)), (List.take 32 (List.drop 64 base3_10812_U)), (List.take 32 (List.drop 96 base3_10812_U))]) base3_10812_ok rfl ?_ base3_10812_leafM_ok ?_ base3_10812_rest
  · rw [base3_10812_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10812_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10812_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10812_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_10812_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 10813. A private group that is empty is not listed. -/
def base3_10813 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 4}, {2, 4}, {2, 5}, {3, 5}, {4, 5}, {0, 1, 4}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_10813_nz : NeZero base3_10813.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_10813_U : List (Fin base3_10813.n × Fin base3_10813.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (8 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (8 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (1 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (7 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (13 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (6 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (11 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15))]

theorem base3_10813_unknowns : base3_10813.unknownList = base3_10813_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_10813_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 1), 1), (.pos (.cap 5), 1),
    (.pos (.paircap 7 9), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {0, 2} [0, 1, 3]), 1),
    (.pos (.floor {0, 3} [0, 1, 4, 7]), 1), (.pos (.floor {2, 4} [0, 3, 5, 9]), 1), (.pos (.floor {3, 4} [0, 4, 5]), 1),
    (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 8, 13]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 2),
    (.pos (.contact 0 3), 1), (.pos (.contact 0 6), 1), (.pos (.nosilent 0 7 1 4), 2),
    (.pos (.sees 0 4 [5, 8, 9, 12, 13, 14]), 1), (.pos (.sees 0 5 [6, 10, 11, 12, 14]), 2), (.pos (.sees 1 5 [6, 10, 11, 12, 14]), 1),
    (.pos (.sees 5 0 [1, 7, 13]), 1), (.pos (.sees 5 5 [6, 10, 11, 12, 14]), 1), (.pos (.sees 9 0 [1, 7, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_10813_leafM : List (List ℕ) :=
  [[], [], [], [], [17], [11], [147], [553], [49], [8487], [], [], [], [], [], [29472], [23616], [23616], [8322], [23616], [8322]]

/-- The masks are those of the entries. -/
theorem base3_10813_leafM_ok : base3_10813_leafM = base3_10813_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_10813_plainE : base3_10813.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_10813_inj : Function.Injective base3_10813.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_10813_ok : Leaf.okPart base3_10813 [] base3_10813_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_10813_chunk0 : Leaf.unkPartM base3_10813_leaf base3_10813_leafM (List.take 32 base3_10813_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_10813_chunk1 : Leaf.unkPartM base3_10813_leaf base3_10813_leafM (List.take 32 (List.drop 32 base3_10813_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_10813_chunk2 : Leaf.unkPartM base3_10813_leaf base3_10813_leafM (List.take 32 (List.drop 64 base3_10813_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_10813_chunk3 : Leaf.unkPartM base3_10813_leaf base3_10813_leafM (List.take 32 (List.drop 96 base3_10813_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_10813_chunk4 : Leaf.unkPartM base3_10813_leaf base3_10813_leafM (List.take 32 (List.drop 128 base3_10813_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_10813_rest : Leaf.restPart base3_10813 base3_10813_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_10813_checked : Leaf.check base3_10813 [] base3_10813_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_10813) (ok := base3_10813_leaf) (chunks := [(List.take 32 base3_10813_U), (List.take 32 (List.drop 32 base3_10813_U)), (List.take 32 (List.drop 64 base3_10813_U)), (List.take 32 (List.drop 96 base3_10813_U)), (List.take 32 (List.drop 128 base3_10813_U))]) base3_10813_ok rfl ?_ base3_10813_leafM_ok ?_ base3_10813_rest
  · rw [base3_10813_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10813_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10813_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10813_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10813_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_10813_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 10814. A private group that is empty is not listed. -/
def base3_10814 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 4}, {2, 5}, {3, 4}, {0, 1, 4}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 3, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_10814_nz : NeZero base3_10814.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_10814_U : List (Fin base3_10814.n × Fin base3_10814.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (6 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13))]

theorem base3_10814_unknowns : base3_10814.unknownList = base3_10814_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_10814_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.paircap 3 6), 2),
    (.pos (.floor {0, 1} [0, 1, 2]), 1), (.pos (.floor {0, 3} [0, 1, 4, 7]), 1), (.pos (.impossibleFloor {2, 5} [0, 3, 6, 9]), 2),
    (.pos (.innerFloor {2, 5} [0, 3, 6, 9]), 1), (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 9]), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 4), 1), (.pos (.nosilent 0 7 1 4), 1), (.pos (.sees 0 4 [5, 8, 10, 11, 12]), 2),
    (.pos (.sees 1 4 [5, 8, 10, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_10814_leafM : List (List ℕ) :=
  [[], [], [], [7], [147], [], [585], [587], [], [], [], [7456], [7456]]

/-- The masks are those of the entries. -/
theorem base3_10814_leafM_ok : base3_10814_leafM = base3_10814_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_10814_plainE : base3_10814.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_10814_inj : Function.Injective base3_10814.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_10814_ok : Leaf.okPart base3_10814 [] base3_10814_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_10814_chunk0 : Leaf.unkPartM base3_10814_leaf base3_10814_leafM (List.take 32 base3_10814_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_10814_chunk1 : Leaf.unkPartM base3_10814_leaf base3_10814_leafM (List.take 32 (List.drop 32 base3_10814_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_10814_chunk2 : Leaf.unkPartM base3_10814_leaf base3_10814_leafM (List.take 32 (List.drop 64 base3_10814_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_10814_chunk3 : Leaf.unkPartM base3_10814_leaf base3_10814_leafM (List.take 32 (List.drop 96 base3_10814_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_10814_rest : Leaf.restPart base3_10814 base3_10814_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_10814_checked : Leaf.check base3_10814 [] base3_10814_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_10814) (ok := base3_10814_leaf) (chunks := [(List.take 32 base3_10814_U), (List.take 32 (List.drop 32 base3_10814_U)), (List.take 32 (List.drop 64 base3_10814_U)), (List.take 32 (List.drop 96 base3_10814_U))]) base3_10814_ok rfl ?_ base3_10814_leafM_ok ?_ base3_10814_rest
  · rw [base3_10814_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10814_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10814_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10814_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_10814_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 10815. A private group that is empty is not listed. -/
def base3_10815 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 4}, {2, 5}, {3, 4}, {3, 5}, {0, 1, 4}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 2, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_10815_nz : NeZero base3_10815.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_10815_U : List (Fin base3_10815.n × Fin base3_10815.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14))]

theorem base3_10815_unknowns : base3_10815.unknownList = base3_10815_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_10815_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 6), 1), (.pos (.floor {2, 5} [0, 3, 6, 9]), 1),
    (.pos (.floor {3, 5} [0, 4, 6, 11]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 4), 1), (.pos (.pair 1 6 (none : Option (Fin 14))), 1), (.pos (.pair 2 6 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 4 [5, 8, 10, 12, 13]), 1), (.pos (.sees 6 4 [5, 8, 10, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_10815_leafM : List (List ℕ) :=
  [[], [], [585], [2129], [], [], [], [], [], [13600], [13600]]

/-- The masks are those of the entries. -/
theorem base3_10815_leafM_ok : base3_10815_leafM = base3_10815_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_10815_plainE : base3_10815.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_10815_inj : Function.Injective base3_10815.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_10815_ok : Leaf.okPart base3_10815 [] base3_10815_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_10815_chunk0 : Leaf.unkPartM base3_10815_leaf base3_10815_leafM (List.take 32 base3_10815_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_10815_chunk1 : Leaf.unkPartM base3_10815_leaf base3_10815_leafM (List.take 32 (List.drop 32 base3_10815_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_10815_chunk2 : Leaf.unkPartM base3_10815_leaf base3_10815_leafM (List.take 32 (List.drop 64 base3_10815_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_10815_chunk3 : Leaf.unkPartM base3_10815_leaf base3_10815_leafM (List.take 32 (List.drop 96 base3_10815_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_10815_rest : Leaf.restPart base3_10815 base3_10815_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_10815_checked : Leaf.check base3_10815 [] base3_10815_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_10815) (ok := base3_10815_leaf) (chunks := [(List.take 32 base3_10815_U), (List.take 32 (List.drop 32 base3_10815_U)), (List.take 32 (List.drop 64 base3_10815_U)), (List.take 32 (List.drop 96 base3_10815_U))]) base3_10815_ok rfl ?_ base3_10815_leafM_ok ?_ base3_10815_rest
  · rw [base3_10815_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10815_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10815_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10815_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_10815_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 10816. A private group that is empty is not listed. -/
def base3_10816 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 4}, {2, 5}, {3, 4}, {4, 5}, {0, 1, 4}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 2, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_10816_nz : NeZero base3_10816.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_10816_U : List (Fin base3_10816.n × Fin base3_10816.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14))]

theorem base3_10816_unknowns : base3_10816.unknownList = base3_10816_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_10816_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 3 6), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.floor {2, 5} [0, 3, 6, 9]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 4), 1), (.pos (.sees 0 4 [5, 8, 10, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_10816_leafM : List (List ℕ) :=
  [[], [], [17], [585], [], [], [], [15648]]

/-- The masks are those of the entries. -/
theorem base3_10816_leafM_ok : base3_10816_leafM = base3_10816_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_10816_plainE : base3_10816.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_10816_inj : Function.Injective base3_10816.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_10816_ok : Leaf.okPart base3_10816 [] base3_10816_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_10816_chunk0 : Leaf.unkPartM base3_10816_leaf base3_10816_leafM (List.take 32 base3_10816_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_10816_chunk1 : Leaf.unkPartM base3_10816_leaf base3_10816_leafM (List.take 32 (List.drop 32 base3_10816_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_10816_chunk2 : Leaf.unkPartM base3_10816_leaf base3_10816_leafM (List.take 32 (List.drop 64 base3_10816_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_10816_chunk3 : Leaf.unkPartM base3_10816_leaf base3_10816_leafM (List.take 32 (List.drop 96 base3_10816_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_10816_rest : Leaf.restPart base3_10816 base3_10816_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_10816_checked : Leaf.check base3_10816 [] base3_10816_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_10816) (ok := base3_10816_leaf) (chunks := [(List.take 32 base3_10816_U), (List.take 32 (List.drop 32 base3_10816_U)), (List.take 32 (List.drop 64 base3_10816_U)), (List.take 32 (List.drop 96 base3_10816_U))]) base3_10816_ok rfl ?_ base3_10816_leafM_ok ?_ base3_10816_rest
  · rw [base3_10816_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10816_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10816_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10816_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_10816_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 10817. A private group that is empty is not listed. -/
def base3_10817 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 4}, {2, 5}, {3, 5}, {4, 5}, {0, 1, 4}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 2, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_10817_nz : NeZero base3_10817.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_10817_U : List (Fin base3_10817.n × Fin base3_10817.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14))]

theorem base3_10817_unknowns : base3_10817.unknownList = base3_10817_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_10817_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 6), 1), (.pos (.floor {2, 5} [0, 3, 6, 9]), 1),
    (.pos (.floor {3, 5} [0, 4, 6, 10]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 4), 1), (.pos (.pair 1 6 (none : Option (Fin 14))), 1), (.pos (.pair 2 6 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 4 [5, 8, 11, 12, 13]), 1), (.pos (.sees 6 4 [5, 8, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_10817_leafM : List (List ℕ) :=
  [[], [], [585], [1105], [], [], [], [], [], [14624], [14624]]

/-- The masks are those of the entries. -/
theorem base3_10817_leafM_ok : base3_10817_leafM = base3_10817_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_10817_plainE : base3_10817.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_10817_inj : Function.Injective base3_10817.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_10817_ok : Leaf.okPart base3_10817 [] base3_10817_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_10817_chunk0 : Leaf.unkPartM base3_10817_leaf base3_10817_leafM (List.take 32 base3_10817_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_10817_chunk1 : Leaf.unkPartM base3_10817_leaf base3_10817_leafM (List.take 32 (List.drop 32 base3_10817_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_10817_chunk2 : Leaf.unkPartM base3_10817_leaf base3_10817_leafM (List.take 32 (List.drop 64 base3_10817_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_10817_chunk3 : Leaf.unkPartM base3_10817_leaf base3_10817_leafM (List.take 32 (List.drop 96 base3_10817_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_10817_rest : Leaf.restPart base3_10817 base3_10817_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_10817_checked : Leaf.check base3_10817 [] base3_10817_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_10817) (ok := base3_10817_leaf) (chunks := [(List.take 32 base3_10817_U), (List.take 32 (List.drop 32 base3_10817_U)), (List.take 32 (List.drop 64 base3_10817_U)), (List.take 32 (List.drop 96 base3_10817_U))]) base3_10817_ok rfl ?_ base3_10817_leafM_ok ?_ base3_10817_rest
  · rw [base3_10817_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10817_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10817_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10817_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_10817_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 10818. A private group that is empty is not listed. -/
def base3_10818 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 5}, {2, 3}, {2, 4}, {4, 5}, {0, 1, 4}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 2, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_10818_nz : NeZero base3_10818.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_10818_U : List (Fin base3_10818.n × Fin base3_10818.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14))]

theorem base3_10818_unknowns : base3_10818.unknownList = base3_10818_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_10818_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 2 6), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.floor {1, 5} [0, 2, 6, 8]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 7 1 4), 1), (.pos (.nosilent 0 9 3 4), 1), (.pos (.sees 0 4 [5, 10, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_10818_leafM : List (List ℕ) :=
  [[], [], [17], [325], [], [], [], [], [15392]]

/-- The masks are those of the entries. -/
theorem base3_10818_leafM_ok : base3_10818_leafM = base3_10818_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_10818_plainE : base3_10818.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_10818_inj : Function.Injective base3_10818.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_10818_ok : Leaf.okPart base3_10818 [] base3_10818_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_10818_chunk0 : Leaf.unkPartM base3_10818_leaf base3_10818_leafM (List.take 32 base3_10818_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_10818_chunk1 : Leaf.unkPartM base3_10818_leaf base3_10818_leafM (List.take 32 (List.drop 32 base3_10818_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_10818_chunk2 : Leaf.unkPartM base3_10818_leaf base3_10818_leafM (List.take 32 (List.drop 64 base3_10818_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_10818_chunk3 : Leaf.unkPartM base3_10818_leaf base3_10818_leafM (List.take 32 (List.drop 96 base3_10818_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_10818_rest : Leaf.restPart base3_10818 base3_10818_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_10818_checked : Leaf.check base3_10818 [] base3_10818_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_10818) (ok := base3_10818_leaf) (chunks := [(List.take 32 base3_10818_U), (List.take 32 (List.drop 32 base3_10818_U)), (List.take 32 (List.drop 64 base3_10818_U)), (List.take 32 (List.drop 96 base3_10818_U))]) base3_10818_ok rfl ?_ base3_10818_leafM_ok ?_ base3_10818_rest
  · rw [base3_10818_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10818_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10818_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10818_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_10818_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 10819. A private group that is empty is not listed. -/
def base3_10819 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 5}, {2, 4}, {3, 5}, {0, 1, 4}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 2, 2, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_10819_nz : NeZero base3_10819.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_10819_U : List (Fin base3_10819.n × Fin base3_10819.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (6 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13))]

theorem base3_10819_unknowns : base3_10819.unknownList = base3_10819_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_10819_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 6), 1), (.pos (.floor {1, 5} [0, 2, 6, 8]), 1),
    (.pos (.floor {3, 5} [0, 4, 6, 10]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 7 1 4), 1), (.pos (.sees 0 4 [5, 9, 11, 12]), 1), (.pos (.sees 6 0 [1, 7, 11]), 1),
    (.pos (.sees 6 2 [3, 9]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_10819_leafM : List (List ℕ) :=
  [[], [], [325], [1105], [], [], [], [6688], [2178], [520]]

/-- The masks are those of the entries. -/
theorem base3_10819_leafM_ok : base3_10819_leafM = base3_10819_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_10819_plainE : base3_10819.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_10819_inj : Function.Injective base3_10819.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_10819_ok : Leaf.okPart base3_10819 [] base3_10819_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_10819_chunk0 : Leaf.unkPartM base3_10819_leaf base3_10819_leafM (List.take 32 base3_10819_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_10819_chunk1 : Leaf.unkPartM base3_10819_leaf base3_10819_leafM (List.take 32 (List.drop 32 base3_10819_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_10819_chunk2 : Leaf.unkPartM base3_10819_leaf base3_10819_leafM (List.take 32 (List.drop 64 base3_10819_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_10819_chunk3 : Leaf.unkPartM base3_10819_leaf base3_10819_leafM (List.take 32 (List.drop 96 base3_10819_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_10819_rest : Leaf.restPart base3_10819 base3_10819_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_10819_checked : Leaf.check base3_10819 [] base3_10819_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_10819) (ok := base3_10819_leaf) (chunks := [(List.take 32 base3_10819_U), (List.take 32 (List.drop 32 base3_10819_U)), (List.take 32 (List.drop 64 base3_10819_U)), (List.take 32 (List.drop 96 base3_10819_U))]) base3_10819_ok rfl ?_ base3_10819_leafM_ok ?_ base3_10819_rest
  · rw [base3_10819_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10819_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10819_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_10819_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_10819_chunk3

end Erdos151
