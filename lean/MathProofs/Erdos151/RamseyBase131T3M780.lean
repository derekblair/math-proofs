import MathProofs.Erdos151.RamseyClassFast

/-! Representatives 15600 to 15619 of the count triple (7, 19, 37) at 131 edges.
Every representative is a configuration with one leaf whose certificate the kernel
checks in parts: the entries, the unknowns in chunks (by the values of their positions and
the bit masks of their lists), and the remaining conditions. The unknowns are listed once;
the chunks are cuts of that list. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15600. A private group that is empty is not listed. -/
def base3_15600 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {2, 4}, {3, 5}, {4, 5}, {1, 2, 5}, {3, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_15600_nz : NeZero base3_15600.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_15600_U : List (Fin base3_15600.n × Fin base3_15600.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15))]

theorem base3_15600_unknowns : base3_15600.unknownList = base3_15600_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_15600_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 1), 1), (.pos (.cap 4), 2),
    (.pos (.cap 5), 2), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 9]), 1), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 8, 10]), 1),
    (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 11, 12, 14]), 1),
    (.pos (.floor {0, 3, 4, 5} [0, 1, 4, 5, 6, 11, 12, 14]), 1), (.pos (.contact 0 1), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.nosilent 0 8 1 3), 1), (.pos (.sees 0 1 [2, 7, 9, 13]), 1), (.pos (.sees 0 2 [3, 8, 10, 13]), 1),
    (.pos (.sees 0 5 [6, 11, 12, 13, 14]), 1), (.pos (.sees 4 0 [1, 7, 8]), 1), (.pos (.sees 4 2 [3, 8, 10, 13]), 1),
    (.pos (.sees 5 0 [1, 7, 8]), 1), (.pos (.sees 5 1 [2, 7, 9, 13]), 1), (.pos (.sees 13 0 [1, 7, 8]), 1),
    (.pos (.sees 13 3 [4, 9, 11, 14]), 1), (.pos (.sees 13 4 [5, 10, 12, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_15600_leafM : List (List ℕ) :=
  [[], [], [], [], [663], [1323], [565], [1081], [22641], [22643], [], [], [], [8836], [9480], [30784], [386], [9480], [386], [8836], [386], [18960], [21536]]

/-- The masks are those of the entries. -/
theorem base3_15600_leafM_ok : base3_15600_leafM = base3_15600_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_15600_plainE : base3_15600.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_15600_inj : Function.Injective base3_15600.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_15600_ok : Leaf.okPart base3_15600 [] base3_15600_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_15600_chunk0 : Leaf.unkPartM base3_15600_leaf base3_15600_leafM (List.take 32 base3_15600_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_15600_chunk1 : Leaf.unkPartM base3_15600_leaf base3_15600_leafM (List.take 32 (List.drop 32 base3_15600_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_15600_chunk2 : Leaf.unkPartM base3_15600_leaf base3_15600_leafM (List.take 32 (List.drop 64 base3_15600_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_15600_chunk3 : Leaf.unkPartM base3_15600_leaf base3_15600_leafM (List.take 32 (List.drop 96 base3_15600_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_15600_chunk4 : Leaf.unkPartM base3_15600_leaf base3_15600_leafM (List.take 32 (List.drop 128 base3_15600_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_15600_rest : Leaf.restPart base3_15600 base3_15600_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_15600_checked : Leaf.check base3_15600 [] base3_15600_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_15600) (ok := base3_15600_leaf) (chunks := [(List.take 32 base3_15600_U), (List.take 32 (List.drop 32 base3_15600_U)), (List.take 32 (List.drop 64 base3_15600_U)), (List.take 32 (List.drop 96 base3_15600_U)), (List.take 32 (List.drop 128 base3_15600_U))]) base3_15600_ok rfl ?_ base3_15600_leafM_ok ?_ base3_15600_rest
  · rw [base3_15600_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15600_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15600_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15600_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15600_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_15600_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15601. A private group that is empty is not listed. -/
def base3_15601 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {2, 4}, {3, 5}, {4, 5}, {1, 3, 5}, {2, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_15601_nz : NeZero base3_15601.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_15601_U : List (Fin base3_15601.n × Fin base3_15601.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (9 : Fin 15))]

theorem base3_15601_unknowns : base3_15601.unknownList = base3_15601_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_15601_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.cap 6), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 1), (.pos (.floor {1, 2, 5} [0, 2, 3, 6]), 1),
    (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 11, 13]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 10, 12, 14]), 1), (.pos (.contact 0 1), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 1 3), 1), (.pos (.sees 0 3 [4, 9, 11, 13]), 1),
    (.pos (.sees 0 4 [5, 10, 12, 14]), 1), (.pos (.sees 2 4 [5, 10, 12, 14]), 1), (.pos (.sees 3 3 [4, 9, 11, 13]), 1),
    (.pos (.sees 6 0 [1, 7, 8]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_15601_leafM : List (List ℕ) :=
  [[], [], [], [], [399], [77], [10837], [21609], [], [], [], [10768], [21536], [21536], [10768], [386]]

/-- The masks are those of the entries. -/
theorem base3_15601_leafM_ok : base3_15601_leafM = base3_15601_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_15601_plainE : base3_15601.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_15601_inj : Function.Injective base3_15601.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_15601_ok : Leaf.okPart base3_15601 [] base3_15601_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_15601_chunk0 : Leaf.unkPartM base3_15601_leaf base3_15601_leafM (List.take 32 base3_15601_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_15601_chunk1 : Leaf.unkPartM base3_15601_leaf base3_15601_leafM (List.take 32 (List.drop 32 base3_15601_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_15601_chunk2 : Leaf.unkPartM base3_15601_leaf base3_15601_leafM (List.take 32 (List.drop 64 base3_15601_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_15601_chunk3 : Leaf.unkPartM base3_15601_leaf base3_15601_leafM (List.take 32 (List.drop 96 base3_15601_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_15601_chunk4 : Leaf.unkPartM base3_15601_leaf base3_15601_leafM (List.take 32 (List.drop 128 base3_15601_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_15601_rest : Leaf.restPart base3_15601 base3_15601_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_15601_checked : Leaf.check base3_15601 [] base3_15601_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_15601) (ok := base3_15601_leaf) (chunks := [(List.take 32 base3_15601_U), (List.take 32 (List.drop 32 base3_15601_U)), (List.take 32 (List.drop 64 base3_15601_U)), (List.take 32 (List.drop 96 base3_15601_U)), (List.take 32 (List.drop 128 base3_15601_U))]) base3_15601_ok rfl ?_ base3_15601_leafM_ok ?_ base3_15601_rest
  · rw [base3_15601_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15601_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15601_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15601_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15601_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_15601_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15602. A private group that is empty is not listed. -/
def base3_15602 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {3, 4}, {3, 5}, {4, 5}, {0, 2, 4}, {1, 2, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_15602_nz : NeZero base3_15602.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_15602_U : List (Fin base3_15602.n × Fin base3_15602.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (14 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (14 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (13 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (6 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (11 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (5 : Fin 15)), ((14 : Fin 15), (10 : Fin 15))]

theorem base3_15602_unknowns : base3_15602.unknownList = base3_15602_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_15602_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 4), 1), (.pos (.cap 5), 1), (.pos (.cap 6), 1),
    (.pos (.paircap 8 9), 1), (.pos (.floor {0, 1} [0, 1, 2, 7]), 1), (.pos (.floor {3, 4} [0, 4, 5, 10]), 1),
    (.pos (.floor {4, 5} [0, 5, 6, 12]), 1), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 9]), 1), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 8, 13]), 1),
    (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 14]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 11]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 10, 11, 12]), 1),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 2), 2),
    (.pos (.nosilent 0 8 1 3), 1), (.pos (.pair 1 4 (none : Option (Fin 15))), 1), (.pos (.pair 1 6 (none : Option (Fin 15))), 1),
    (.pos (.sees 0 2 [3, 8, 13, 14]), 2), (.pos (.sees 0 3 [4, 9, 10, 11]), 1), (.pos (.sees 0 4 [5, 10, 12, 13]), 1),
    (.pos (.sees 0 5 [6, 11, 12, 14]), 1), (.pos (.sees 1 4 [5, 10, 12, 13]), 1), (.pos (.sees 2 4 [5, 10, 12, 13]), 1),
    (.pos (.sees 4 2 [3, 8, 13, 14]), 1), (.pos (.sees 5 1 [2, 7, 9, 14]), 1), (.pos (.sees 6 0 [1, 7, 8, 13]), 1),
    (.pos (.sees 8 1 [2, 7, 9, 14]), 1), (.pos (.sees 14 0 [1, 7, 8, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_15602_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [135], [1073], [4193], [663], [8491], [16461], [2645], [7281], [], [], [], [], [], [], [24840], [3600], [13344], [22592], [13344], [13344], [24840], [17028], [8578], [17028], [8578]]

/-- The masks are those of the entries. -/
theorem base3_15602_leafM_ok : base3_15602_leafM = base3_15602_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_15602_plainE : base3_15602.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_15602_inj : Function.Injective base3_15602.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_15602_ok : Leaf.okPart base3_15602 [] base3_15602_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_15602_chunk0 : Leaf.unkPartM base3_15602_leaf base3_15602_leafM (List.take 32 base3_15602_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_15602_chunk1 : Leaf.unkPartM base3_15602_leaf base3_15602_leafM (List.take 32 (List.drop 32 base3_15602_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_15602_chunk2 : Leaf.unkPartM base3_15602_leaf base3_15602_leafM (List.take 32 (List.drop 64 base3_15602_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_15602_chunk3 : Leaf.unkPartM base3_15602_leaf base3_15602_leafM (List.take 32 (List.drop 96 base3_15602_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_15602_chunk4 : Leaf.unkPartM base3_15602_leaf base3_15602_leafM (List.take 32 (List.drop 128 base3_15602_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_15602_rest : Leaf.restPart base3_15602 base3_15602_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_15602_checked : Leaf.check base3_15602 [] base3_15602_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_15602) (ok := base3_15602_leaf) (chunks := [(List.take 32 base3_15602_U), (List.take 32 (List.drop 32 base3_15602_U)), (List.take 32 (List.drop 64 base3_15602_U)), (List.take 32 (List.drop 96 base3_15602_U)), (List.take 32 (List.drop 128 base3_15602_U))]) base3_15602_ok rfl ?_ base3_15602_leafM_ok ?_ base3_15602_rest
  · rw [base3_15602_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15602_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15602_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15602_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15602_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_15602_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15603. A private group that is empty is not listed. -/
def base3_15603 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {3, 4}, {3, 5}, {4, 5}, {1, 2, 4}, {1, 2, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_15603_nz : NeZero base3_15603.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_15603_U : List (Fin base3_15603.n × Fin base3_15603.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (14 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (14 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (13 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (6 : Fin 15)), ((13 : Fin 15), (11 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (5 : Fin 15)), ((14 : Fin 15), (10 : Fin 15))]

theorem base3_15603_unknowns : base3_15603.unknownList = base3_15603_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_15603_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 18), (.pos (.cap 2), 6), (.pos (.cap 3), 4),
    (.pos (.cap 4), 6), (.pos (.cap 5), 4), (.pos (.cap 6), 4),
    (.pos (.paircap 9 12), 2), (.pos (.floor {0, 1} [0, 1, 2, 7]), 6), (.pos (.floor {0, 2} [0, 1, 3, 8]), 4),
    (.pos (.floor {1, 3} [0, 2, 4, 9]), 4), (.pos (.floor {3, 4} [0, 4, 5, 10]), 1), (.pos (.floor {3, 5} [0, 4, 6, 11]), 1),
    (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 13]), 1), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 14]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 10]), 2),
    (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 11]), 2), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11]), 1),
    (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 10, 11, 12]), 4), (.pos (.floor {1, 2, 3, 4} [0, 2, 3, 4, 5, 9, 10, 13]), 2), (.pos (.floor {1, 2, 3, 5} [0, 2, 3, 4, 6, 9, 11, 14]), 2),
    (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 12, 13, 14]), 4), (.pos (.contact 0 1), 8), (.pos (.contact 0 4), 1),
    (.pos (.contact 0 5), 2), (.pos (.contact 0 6), 2), (.pos (.nosilent 0 7 1 2), 12),
    (.pos (.nosilent 0 8 1 3), 8), (.pos (.pair 1 4 (none : Option (Fin 15))), 4), (.pos (.sees 0 2 [3, 8, 13, 14]), 6),
    (.pos (.sees 0 3 [4, 9, 10, 11]), 3), (.pos (.sees 0 4 [5, 10, 12, 13]), 5), (.pos (.sees 0 5 [6, 11, 12, 14]), 5),
    (.pos (.sees 2 4 [5, 10, 12, 13]), 1), (.pos (.sees 2 5 [6, 11, 12, 14]), 1), (.pos (.sees 4 0 [1, 7, 8]), 2),
    (.pos (.sees 4 2 [3, 8, 13, 14]), 4), (.pos (.sees 5 0 [1, 7, 8]), 4), (.pos (.sees 6 0 [1, 7, 8]), 4),
    (.pos (.sees 7 2 [3, 8, 13, 14]), 4), (.pos (.sees 12 3 [4, 9, 10, 11]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_15603_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [135], [267], [533], [1073], [2129], [8237], [16461], [1589], [2645], [1081], [2137], [7281], [9789], [19037], [28781], [], [], [], [], [], [], [], [24840], [3600], [13344], [22592], [13344], [22592], [386], [24840], [386], [386], [24840], [3600]]

/-- The masks are those of the entries. -/
theorem base3_15603_leafM_ok : base3_15603_leafM = base3_15603_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_15603_plainE : base3_15603.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_15603_inj : Function.Injective base3_15603.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_15603_ok : Leaf.okPart base3_15603 [] base3_15603_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_15603_chunk0 : Leaf.unkPartM base3_15603_leaf base3_15603_leafM (List.take 32 base3_15603_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_15603_chunk1 : Leaf.unkPartM base3_15603_leaf base3_15603_leafM (List.take 32 (List.drop 32 base3_15603_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_15603_chunk2 : Leaf.unkPartM base3_15603_leaf base3_15603_leafM (List.take 32 (List.drop 64 base3_15603_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_15603_chunk3 : Leaf.unkPartM base3_15603_leaf base3_15603_leafM (List.take 32 (List.drop 96 base3_15603_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_15603_chunk4 : Leaf.unkPartM base3_15603_leaf base3_15603_leafM (List.take 32 (List.drop 128 base3_15603_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_15603_rest : Leaf.restPart base3_15603 base3_15603_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_15603_checked : Leaf.check base3_15603 [] base3_15603_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_15603) (ok := base3_15603_leaf) (chunks := [(List.take 32 base3_15603_U), (List.take 32 (List.drop 32 base3_15603_U)), (List.take 32 (List.drop 64 base3_15603_U)), (List.take 32 (List.drop 96 base3_15603_U)), (List.take 32 (List.drop 128 base3_15603_U))]) base3_15603_ok rfl ?_ base3_15603_leafM_ok ?_ base3_15603_rest
  · rw [base3_15603_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15603_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15603_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15603_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15603_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_15603_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15604. A private group that is empty is not listed. -/
def base3_15604 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {3, 4}, {4, 5}, {0, 1, 2}, {2, 3, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_15604_nz : NeZero base3_15604.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_15604_U : List (Fin base3_15604.n × Fin base3_15604.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base3_15604_unknowns : base3_15604.unknownList = base3_15604_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_15604_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 5), 1), (.pos (.floor {3, 4} [0, 4, 5, 10]), 1),
    (.pos (.floor {4, 5} [0, 5, 6, 11]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 8 1 3), 1), (.pos (.pair 1 5 (none : Option (Fin 14))), 1), (.pos (.pair 3 5 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 1 [2, 7, 9, 12]), 1), (.pos (.sees 5 1 [2, 7, 9, 12]), 1), (.pos (.sees 13 4 [5, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_15604_leafM : List (List ℕ) :=
  [[], [], [1073], [2145], [], [], [], [], [], [4740], [4740], [3104]]

/-- The masks are those of the entries. -/
theorem base3_15604_leafM_ok : base3_15604_leafM = base3_15604_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_15604_plainE : base3_15604.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_15604_inj : Function.Injective base3_15604.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_15604_ok : Leaf.okPart base3_15604 [] base3_15604_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_15604_chunk0 : Leaf.unkPartM base3_15604_leaf base3_15604_leafM (List.take 32 base3_15604_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_15604_chunk1 : Leaf.unkPartM base3_15604_leaf base3_15604_leafM (List.take 32 (List.drop 32 base3_15604_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_15604_chunk2 : Leaf.unkPartM base3_15604_leaf base3_15604_leafM (List.take 32 (List.drop 64 base3_15604_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_15604_chunk3 : Leaf.unkPartM base3_15604_leaf base3_15604_leafM (List.take 32 (List.drop 96 base3_15604_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_15604_rest : Leaf.restPart base3_15604 base3_15604_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_15604_checked : Leaf.check base3_15604 [] base3_15604_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_15604) (ok := base3_15604_leaf) (chunks := [(List.take 32 base3_15604_U), (List.take 32 (List.drop 32 base3_15604_U)), (List.take 32 (List.drop 64 base3_15604_U)), (List.take 32 (List.drop 96 base3_15604_U))]) base3_15604_ok rfl ?_ base3_15604_leafM_ok ?_ base3_15604_rest
  · rw [base3_15604_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15604_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15604_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15604_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_15604_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15605. A private group that is empty is not listed. -/
def base3_15605 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {3, 4}, {4, 5}, {0, 2, 3}, {1, 2, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_15605_nz : NeZero base3_15605.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_15605_U : List (Fin base3_15605.n × Fin base3_15605.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (10 : Fin 14))]

theorem base3_15605_unknowns : base3_15605.unknownList = base3_15605_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_15605_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 1), 1), (.pos (.cap 4), 1),
    (.pos (.cap 5), 3), (.pos (.cap 10), 1), (.pos (.floor {0, 1} [0, 1, 2, 7]), 1),
    (.pos (.floor {2, 4} [0, 3, 5]), 1), (.pos (.floor {3, 4} [0, 4, 5, 10]), 1), (.pos (.floor {4, 5} [0, 5, 6, 11]), 1),
    (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 11]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 10]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 10, 11]), 1),
    (.pos (.floor {0, 2, 3, 4} [0, 1, 3, 4, 5, 8, 10, 12]), 1), (.pos (.contact 0 1), 2), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 1 3), 2), (.pos (.pair 1 5 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 1 [2, 7, 9, 13]), 2), (.pos (.sees 0 2 [3, 8, 12, 13]), 1), (.pos (.sees 0 3 [4, 9, 10, 12]), 1),
    (.pos (.sees 0 5 [6, 11, 13]), 1), (.pos (.sees 1 3 [4, 9, 10, 12]), 1), (.pos (.sees 5 0 [1, 7, 8, 12]), 1),
    (.pos (.sees 5 1 [2, 7, 9, 13]), 2), (.pos (.sees 5 2 [3, 8, 12, 13]), 1), (.pos (.sees 7 3 [4, 9, 10, 12]), 1),
    (.pos (.sees 13 0 [1, 7, 8, 12]), 1), (.pos (.sees 13 3 [4, 9, 10, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_15605_leafM : List (List ℕ) :=
  [[], [], [], [], [], [135], [41], [1073], [2145], [2147], [1589], [3185], [5435], [], [], [], [], [], [8836], [12552], [5648], [10304], [5648], [4482], [8836], [12552], [5648], [4482], [5648]]

/-- The masks are those of the entries. -/
theorem base3_15605_leafM_ok : base3_15605_leafM = base3_15605_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_15605_plainE : base3_15605.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_15605_inj : Function.Injective base3_15605.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_15605_ok : Leaf.okPart base3_15605 [] base3_15605_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_15605_chunk0 : Leaf.unkPartM base3_15605_leaf base3_15605_leafM (List.take 32 base3_15605_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_15605_chunk1 : Leaf.unkPartM base3_15605_leaf base3_15605_leafM (List.take 32 (List.drop 32 base3_15605_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_15605_chunk2 : Leaf.unkPartM base3_15605_leaf base3_15605_leafM (List.take 32 (List.drop 64 base3_15605_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_15605_chunk3 : Leaf.unkPartM base3_15605_leaf base3_15605_leafM (List.take 32 (List.drop 96 base3_15605_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_15605_rest : Leaf.restPart base3_15605 base3_15605_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_15605_checked : Leaf.check base3_15605 [] base3_15605_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_15605) (ok := base3_15605_leaf) (chunks := [(List.take 32 base3_15605_U), (List.take 32 (List.drop 32 base3_15605_U)), (List.take 32 (List.drop 64 base3_15605_U)), (List.take 32 (List.drop 96 base3_15605_U))]) base3_15605_ok rfl ?_ base3_15605_leafM_ok ?_ base3_15605_rest
  · rw [base3_15605_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15605_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15605_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15605_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_15605_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15606. A private group that is empty is not listed. -/
def base3_15606 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {3, 4}, {4, 5}, {0, 2, 5}, {1, 2, 3}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_15606_nz : NeZero base3_15606.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_15606_U : List (Fin base3_15606.n × Fin base3_15606.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (13 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (11 : Fin 14))]

theorem base3_15606_unknowns : base3_15606.unknownList = base3_15606_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_15606_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 5), 2), (.pos (.floor {3, 4} [0, 4, 5, 10]), 2),
    (.pos (.floor {4, 5} [0, 5, 6, 11]), 2), (.pos (.contact 0 1), 2), (.pos (.contact 0 3), 2),
    (.pos (.nosilent 0 8 1 3), 2), (.pos (.pair 1 5 (none : Option (Fin 14))), 1), (.pos (.pair 2 5 (none : Option (Fin 14))), 1),
    (.pos (.pair 3 5 (none : Option (Fin 14))), 1), (.pos (.sees 0 1 [2, 7, 9, 13]), 2), (.pos (.sees 5 0 [1, 7, 8, 12]), 1),
    (.pos (.sees 5 1 [2, 7, 9, 13]), 1), (.pos (.sees 5 2 [3, 8, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_15606_leafM : List (List ℕ) :=
  [[], [], [1073], [2145], [], [], [], [], [], [], [8836], [4482], [8836], [12552]]

/-- The masks are those of the entries. -/
theorem base3_15606_leafM_ok : base3_15606_leafM = base3_15606_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_15606_plainE : base3_15606.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_15606_inj : Function.Injective base3_15606.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_15606_ok : Leaf.okPart base3_15606 [] base3_15606_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_15606_chunk0 : Leaf.unkPartM base3_15606_leaf base3_15606_leafM (List.take 32 base3_15606_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_15606_chunk1 : Leaf.unkPartM base3_15606_leaf base3_15606_leafM (List.take 32 (List.drop 32 base3_15606_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_15606_chunk2 : Leaf.unkPartM base3_15606_leaf base3_15606_leafM (List.take 32 (List.drop 64 base3_15606_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_15606_chunk3 : Leaf.unkPartM base3_15606_leaf base3_15606_leafM (List.take 32 (List.drop 96 base3_15606_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_15606_rest : Leaf.restPart base3_15606 base3_15606_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_15606_checked : Leaf.check base3_15606 [] base3_15606_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_15606) (ok := base3_15606_leaf) (chunks := [(List.take 32 base3_15606_U), (List.take 32 (List.drop 32 base3_15606_U)), (List.take 32 (List.drop 64 base3_15606_U)), (List.take 32 (List.drop 96 base3_15606_U))]) base3_15606_ok rfl ?_ base3_15606_leafM_ok ?_ base3_15606_rest
  · rw [base3_15606_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15606_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15606_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15606_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_15606_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15607. A private group that is empty is not listed. -/
def base3_15607 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {3, 4}, {4, 5}, {1, 2, 3}, {1, 2, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_15607_nz : NeZero base3_15607.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_15607_U : List (Fin base3_15607.n × Fin base3_15607.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (10 : Fin 14))]

theorem base3_15607_unknowns : base3_15607.unknownList = base3_15607_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_15607_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 2), 1), (.pos (.cap 5), 2),
    (.pos (.cap 6), 1), (.pos (.paircap 8 9), 1), (.pos (.floor {0, 1} [0, 1, 2, 7]), 1),
    (.pos (.floor {2, 4} [0, 3, 5]), 1), (.pos (.floor {3, 4} [0, 4, 5, 10]), 1), (.pos (.floor {4, 5} [0, 5, 6, 11]), 3),
    (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 13]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 10]), 1), (.pos (.contact 0 1), 3),
    (.pos (.contact 0 2), 2), (.pos (.nosilent 0 7 1 2), 3), (.pos (.nosilent 0 8 1 3), 2),
    (.pos (.pair 1 5 (none : Option (Fin 14))), 1), (.pos (.pair 2 5 (none : Option (Fin 14))), 1), (.pos (.sees 0 2 [3, 8, 12, 13]), 2),
    (.pos (.sees 0 3 [4, 9, 10, 12]), 2), (.pos (.sees 0 5 [6, 11, 13]), 1), (.pos (.sees 2 5 [6, 11, 13]), 1),
    (.pos (.sees 5 0 [1, 7, 8]), 1), (.pos (.sees 5 1 [2, 7, 9, 12, 13]), 1), (.pos (.sees 5 2 [3, 8, 12, 13]), 1),
    (.pos (.sees 6 0 [1, 7, 8]), 1), (.pos (.sees 6 3 [4, 9, 10, 12]), 1), (.pos (.sees 8 1 [2, 7, 9, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_15607_leafM : List (List ℕ) :=
  [[], [], [], [], [], [135], [41], [1073], [2145], [8269], [1589], [], [], [], [], [], [], [12552], [5648], [10304], [10304], [386], [12932], [12552], [386], [5648], [12932]]

/-- The masks are those of the entries. -/
theorem base3_15607_leafM_ok : base3_15607_leafM = base3_15607_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_15607_plainE : base3_15607.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_15607_inj : Function.Injective base3_15607.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_15607_ok : Leaf.okPart base3_15607 [] base3_15607_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_15607_chunk0 : Leaf.unkPartM base3_15607_leaf base3_15607_leafM (List.take 32 base3_15607_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_15607_chunk1 : Leaf.unkPartM base3_15607_leaf base3_15607_leafM (List.take 32 (List.drop 32 base3_15607_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_15607_chunk2 : Leaf.unkPartM base3_15607_leaf base3_15607_leafM (List.take 32 (List.drop 64 base3_15607_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_15607_chunk3 : Leaf.unkPartM base3_15607_leaf base3_15607_leafM (List.take 32 (List.drop 96 base3_15607_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_15607_rest : Leaf.restPart base3_15607 base3_15607_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_15607_checked : Leaf.check base3_15607 [] base3_15607_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_15607) (ok := base3_15607_leaf) (chunks := [(List.take 32 base3_15607_U), (List.take 32 (List.drop 32 base3_15607_U)), (List.take 32 (List.drop 64 base3_15607_U)), (List.take 32 (List.drop 96 base3_15607_U))]) base3_15607_ok rfl ?_ base3_15607_leafM_ok ?_ base3_15607_rest
  · rw [base3_15607_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15607_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15607_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15607_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_15607_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15608. A private group that is empty is not listed. -/
def base3_15608 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {3, 4}, {4, 5}, {1, 2, 3}, {2, 3, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_15608_nz : NeZero base3_15608.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_15608_U : List (Fin base3_15608.n × Fin base3_15608.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base3_15608_unknowns : base3_15608.unknownList = base3_15608_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_15608_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 5), 1), (.pos (.floor {3, 4} [0, 4, 5, 10]), 1),
    (.pos (.floor {4, 5} [0, 5, 6, 11]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 8 1 3), 1), (.pos (.pair 1 5 (none : Option (Fin 14))), 1), (.pos (.pair 3 5 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 1 [2, 7, 9, 12]), 1), (.pos (.sees 5 1 [2, 7, 9, 12]), 1), (.pos (.sees 13 4 [5, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_15608_leafM : List (List ℕ) :=
  [[], [], [1073], [2145], [], [], [], [], [], [4740], [4740], [3104]]

/-- The masks are those of the entries. -/
theorem base3_15608_leafM_ok : base3_15608_leafM = base3_15608_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_15608_plainE : base3_15608.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_15608_inj : Function.Injective base3_15608.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_15608_ok : Leaf.okPart base3_15608 [] base3_15608_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_15608_chunk0 : Leaf.unkPartM base3_15608_leaf base3_15608_leafM (List.take 32 base3_15608_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_15608_chunk1 : Leaf.unkPartM base3_15608_leaf base3_15608_leafM (List.take 32 (List.drop 32 base3_15608_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_15608_chunk2 : Leaf.unkPartM base3_15608_leaf base3_15608_leafM (List.take 32 (List.drop 64 base3_15608_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_15608_chunk3 : Leaf.unkPartM base3_15608_leaf base3_15608_leafM (List.take 32 (List.drop 96 base3_15608_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_15608_rest : Leaf.restPart base3_15608 base3_15608_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_15608_checked : Leaf.check base3_15608 [] base3_15608_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_15608) (ok := base3_15608_leaf) (chunks := [(List.take 32 base3_15608_U), (List.take 32 (List.drop 32 base3_15608_U)), (List.take 32 (List.drop 64 base3_15608_U)), (List.take 32 (List.drop 96 base3_15608_U))]) base3_15608_ok rfl ?_ base3_15608_leafM_ok ?_ base3_15608_rest
  · rw [base3_15608_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15608_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15608_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15608_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_15608_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15609. A private group that is empty is not listed. -/
def base3_15609 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {3, 4}, {4, 5}, {1, 2, 3}, {2, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_15609_nz : NeZero base3_15609.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_15609_U : List (Fin base3_15609.n × Fin base3_15609.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base3_15609_unknowns : base3_15609.unknownList = base3_15609_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_15609_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.cap 5), 1), (.pos (.floor {1, 4} [0, 2, 5]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 1),
    (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 11, 13]), 1), (.pos (.floor {1, 2, 3, 4} [0, 2, 3, 4, 5, 9, 10, 12]), 1), (.pos (.contact 0 1), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 1 3), 1), (.pos (.sees 0 3 [4, 9, 10, 12]), 1),
    (.pos (.sees 0 5 [6, 11, 13]), 1), (.pos (.sees 2 5 [6, 11, 13]), 1), (.pos (.sees 5 0 [1, 7, 8]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_15609_leafM : List (List ℕ) :=
  [[], [], [], [], [37], [399], [10345], [5693], [], [], [], [5648], [10304], [10304], [386]]

/-- The masks are those of the entries. -/
theorem base3_15609_leafM_ok : base3_15609_leafM = base3_15609_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_15609_plainE : base3_15609.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_15609_inj : Function.Injective base3_15609.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_15609_ok : Leaf.okPart base3_15609 [] base3_15609_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_15609_chunk0 : Leaf.unkPartM base3_15609_leaf base3_15609_leafM (List.take 32 base3_15609_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_15609_chunk1 : Leaf.unkPartM base3_15609_leaf base3_15609_leafM (List.take 32 (List.drop 32 base3_15609_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_15609_chunk2 : Leaf.unkPartM base3_15609_leaf base3_15609_leafM (List.take 32 (List.drop 64 base3_15609_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_15609_chunk3 : Leaf.unkPartM base3_15609_leaf base3_15609_leafM (List.take 32 (List.drop 96 base3_15609_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_15609_rest : Leaf.restPart base3_15609 base3_15609_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_15609_checked : Leaf.check base3_15609 [] base3_15609_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_15609) (ok := base3_15609_leaf) (chunks := [(List.take 32 base3_15609_U), (List.take 32 (List.drop 32 base3_15609_U)), (List.take 32 (List.drop 64 base3_15609_U)), (List.take 32 (List.drop 96 base3_15609_U))]) base3_15609_ok rfl ?_ base3_15609_leafM_ok ?_ base3_15609_rest
  · rw [base3_15609_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15609_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15609_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15609_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_15609_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15610. A private group that is empty is not listed. -/
def base3_15610 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {3, 4}, {4, 5}, {1, 2, 4}, {2, 3, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_15610_nz : NeZero base3_15610.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_15610_U : List (Fin base3_15610.n × Fin base3_15610.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base3_15610_unknowns : base3_15610.unknownList = base3_15610_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_15610_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 2), 1), (.pos (.cap 5), 2),
    (.pos (.paircap 8 9), 1), (.pos (.floor {0, 1} [0, 1, 2, 7]), 1), (.pos (.floor {3, 4} [0, 4, 5, 10]), 1),
    (.pos (.floor {4, 5} [0, 5, 6, 11]), 2), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 12]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 10]), 1),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.nosilent 0 8 1 3), 2), (.pos (.pair 1 5 (none : Option (Fin 14))), 1), (.pos (.sees 0 1 [2, 7, 9, 12]), 1),
    (.pos (.sees 0 2 [3, 8, 12, 13]), 1), (.pos (.sees 0 3 [4, 9, 10, 13]), 1), (.pos (.sees 0 5 [6, 11, 13]), 1),
    (.pos (.sees 2 5 [6, 11, 13]), 1), (.pos (.sees 5 0 [1, 7, 8]), 1), (.pos (.sees 5 1 [2, 7, 9, 12]), 1),
    (.pos (.sees 5 2 [3, 8, 12, 13]), 1), (.pos (.sees 8 1 [2, 7, 9, 12]), 1), (.pos (.sees 13 4 [5, 10, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_15610_leafM : List (List ℕ) :=
  [[], [], [], [], [135], [1073], [2145], [4141], [1589], [], [], [], [], [], [4740], [12552], [9744], [10304], [10304], [386], [4740], [12552], [4740], [7200]]

/-- The masks are those of the entries. -/
theorem base3_15610_leafM_ok : base3_15610_leafM = base3_15610_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_15610_plainE : base3_15610.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_15610_inj : Function.Injective base3_15610.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_15610_ok : Leaf.okPart base3_15610 [] base3_15610_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_15610_chunk0 : Leaf.unkPartM base3_15610_leaf base3_15610_leafM (List.take 32 base3_15610_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_15610_chunk1 : Leaf.unkPartM base3_15610_leaf base3_15610_leafM (List.take 32 (List.drop 32 base3_15610_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_15610_chunk2 : Leaf.unkPartM base3_15610_leaf base3_15610_leafM (List.take 32 (List.drop 64 base3_15610_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_15610_chunk3 : Leaf.unkPartM base3_15610_leaf base3_15610_leafM (List.take 32 (List.drop 96 base3_15610_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_15610_rest : Leaf.restPart base3_15610 base3_15610_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_15610_checked : Leaf.check base3_15610 [] base3_15610_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_15610) (ok := base3_15610_leaf) (chunks := [(List.take 32 base3_15610_U), (List.take 32 (List.drop 32 base3_15610_U)), (List.take 32 (List.drop 64 base3_15610_U)), (List.take 32 (List.drop 96 base3_15610_U))]) base3_15610_ok rfl ?_ base3_15610_leafM_ok ?_ base3_15610_rest
  · rw [base3_15610_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15610_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15610_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15610_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_15610_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15611. A private group that is empty is not listed. -/
def base3_15611 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {3, 4}, {4, 5}, {1, 2, 5}, {2, 3, 4}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_15611_nz : NeZero base3_15611.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_15611_U : List (Fin base3_15611.n × Fin base3_15611.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base3_15611_unknowns : base3_15611.unknownList = base3_15611_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_15611_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 4), 1), (.pos (.cap 5), 2),
    (.pos (.cap 10), 1), (.pos (.floor {4, 5} [0, 5, 6, 11]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 10]), 1),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10, 13]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 10, 11]), 1), (.pos (.contact 0 1), 2),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 1 3), 1), (.pos (.pair 1 5 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 1 [2, 7, 9, 12]), 1), (.pos (.sees 0 2 [3, 8, 12, 13]), 1), (.pos (.sees 4 0 [1, 7, 8]), 1),
    (.pos (.sees 5 0 [1, 7, 8]), 1), (.pos (.sees 5 1 [2, 7, 9, 12]), 1), (.pos (.sees 5 2 [3, 8, 12, 13]), 1),
    (.pos (.sees 10 0 [1, 7, 8]), 1), (.pos (.sees 12 3 [4, 9, 10, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_15611_leafM : List (List ℕ) :=
  [[], [], [], [], [2145], [1589], [9273], [3185], [], [], [], [], [4740], [12552], [386], [386], [4740], [12552], [386], [9744]]

/-- The masks are those of the entries. -/
theorem base3_15611_leafM_ok : base3_15611_leafM = base3_15611_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_15611_plainE : base3_15611.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_15611_inj : Function.Injective base3_15611.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_15611_ok : Leaf.okPart base3_15611 [] base3_15611_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_15611_chunk0 : Leaf.unkPartM base3_15611_leaf base3_15611_leafM (List.take 32 base3_15611_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_15611_chunk1 : Leaf.unkPartM base3_15611_leaf base3_15611_leafM (List.take 32 (List.drop 32 base3_15611_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_15611_chunk2 : Leaf.unkPartM base3_15611_leaf base3_15611_leafM (List.take 32 (List.drop 64 base3_15611_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_15611_chunk3 : Leaf.unkPartM base3_15611_leaf base3_15611_leafM (List.take 32 (List.drop 96 base3_15611_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_15611_rest : Leaf.restPart base3_15611 base3_15611_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_15611_checked : Leaf.check base3_15611 [] base3_15611_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_15611) (ok := base3_15611_leaf) (chunks := [(List.take 32 base3_15611_U), (List.take 32 (List.drop 32 base3_15611_U)), (List.take 32 (List.drop 64 base3_15611_U)), (List.take 32 (List.drop 96 base3_15611_U))]) base3_15611_ok rfl ?_ base3_15611_leafM_ok ?_ base3_15611_rest
  · rw [base3_15611_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15611_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15611_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15611_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_15611_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15612. A private group that is empty is not listed. -/
def base3_15612 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {3, 4}, {4, 5}, {1, 2, 5}, {2, 3, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_15612_nz : NeZero base3_15612.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_15612_U : List (Fin base3_15612.n × Fin base3_15612.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base3_15612_unknowns : base3_15612.unknownList = base3_15612_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_15612_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 5), 1), (.pos (.floor {3, 4} [0, 4, 5, 10]), 1),
    (.pos (.floor {4, 5} [0, 5, 6, 11]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 8 1 3), 1), (.pos (.pair 1 5 (none : Option (Fin 14))), 1), (.pos (.pair 3 5 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 1 [2, 7, 9, 12]), 1), (.pos (.sees 5 1 [2, 7, 9, 12]), 1), (.pos (.sees 13 4 [5, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_15612_leafM : List (List ℕ) :=
  [[], [], [1073], [2145], [], [], [], [], [], [4740], [4740], [3104]]

/-- The masks are those of the entries. -/
theorem base3_15612_leafM_ok : base3_15612_leafM = base3_15612_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_15612_plainE : base3_15612.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_15612_inj : Function.Injective base3_15612.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_15612_ok : Leaf.okPart base3_15612 [] base3_15612_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_15612_chunk0 : Leaf.unkPartM base3_15612_leaf base3_15612_leafM (List.take 32 base3_15612_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_15612_chunk1 : Leaf.unkPartM base3_15612_leaf base3_15612_leafM (List.take 32 (List.drop 32 base3_15612_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_15612_chunk2 : Leaf.unkPartM base3_15612_leaf base3_15612_leafM (List.take 32 (List.drop 64 base3_15612_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_15612_chunk3 : Leaf.unkPartM base3_15612_leaf base3_15612_leafM (List.take 32 (List.drop 96 base3_15612_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_15612_rest : Leaf.restPart base3_15612 base3_15612_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_15612_checked : Leaf.check base3_15612 [] base3_15612_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_15612) (ok := base3_15612_leaf) (chunks := [(List.take 32 base3_15612_U), (List.take 32 (List.drop 32 base3_15612_U)), (List.take 32 (List.drop 64 base3_15612_U)), (List.take 32 (List.drop 96 base3_15612_U))]) base3_15612_ok rfl ?_ base3_15612_leafM_ok ?_ base3_15612_rest
  · rw [base3_15612_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15612_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15612_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15612_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_15612_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15613. A private group that is empty is not listed. -/
def base3_15613 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 5}, {0, 1, 5}, {3, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 2, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_15613_nz : NeZero base3_15613.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_15613_U : List (Fin base3_15613.n × Fin base3_15613.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base3_15613_unknowns : base3_15613.unknownList = base3_15613_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_15613_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 6), (.pos (.cap 2), 2), (.pos (.cap 3), 3),
    (.pos (.cap 4), 2), (.pos (.cap 6), 2), (.pos (.floor {1, 2} [0, 2, 3, 8]), 1),
    (.pos (.floor {2, 3} [0, 3, 4, 9]), 1), (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7, 12]), 2), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 9]), 2),
    (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 8]), 2), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 9]), 2), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 10, 11, 13]), 2),
    (.pos (.contact 0 1), 4), (.pos (.contact 0 2), 1), (.pos (.contact 0 4), 1),
    (.pos (.nosilent 0 7 1 2), 4), (.pos (.pair 2 4 (none : Option (Fin 14))), 2), (.pos (.pair 3 6 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 2 [3, 8, 9]), 1), (.pos (.sees 0 4 [5, 10, 11, 13]), 4), (.pos (.sees 2 4 [5, 10, 11, 13]), 2),
    (.pos (.sees 3 0 [1, 7, 12]), 3), (.pos (.sees 3 4 [5, 10, 11, 13]), 3), (.pos (.sees 4 0 [1, 7, 12]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_15613_leafM : List (List ℕ) :=
  [[], [], [], [], [], [269], [537], [4295], [797], [333], [601], [11377], [], [], [], [], [], [], [776], [11296], [11296], [4226], [11296], [4226]]

/-- The masks are those of the entries. -/
theorem base3_15613_leafM_ok : base3_15613_leafM = base3_15613_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_15613_plainE : base3_15613.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_15613_inj : Function.Injective base3_15613.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_15613_ok : Leaf.okPart base3_15613 [] base3_15613_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_15613_chunk0 : Leaf.unkPartM base3_15613_leaf base3_15613_leafM (List.take 32 base3_15613_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_15613_chunk1 : Leaf.unkPartM base3_15613_leaf base3_15613_leafM (List.take 32 (List.drop 32 base3_15613_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_15613_chunk2 : Leaf.unkPartM base3_15613_leaf base3_15613_leafM (List.take 32 (List.drop 64 base3_15613_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_15613_chunk3 : Leaf.unkPartM base3_15613_leaf base3_15613_leafM (List.take 32 (List.drop 96 base3_15613_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_15613_chunk4 : Leaf.unkPartM base3_15613_leaf base3_15613_leafM (List.take 32 (List.drop 128 base3_15613_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_15613_rest : Leaf.restPart base3_15613 base3_15613_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_15613_checked : Leaf.check base3_15613 [] base3_15613_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_15613) (ok := base3_15613_leaf) (chunks := [(List.take 32 base3_15613_U), (List.take 32 (List.drop 32 base3_15613_U)), (List.take 32 (List.drop 64 base3_15613_U)), (List.take 32 (List.drop 96 base3_15613_U)), (List.take 32 (List.drop 128 base3_15613_U))]) base3_15613_ok rfl ?_ base3_15613_leafM_ok ?_ base3_15613_rest
  · rw [base3_15613_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15613_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15613_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15613_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15613_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_15613_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15614. A private group that is empty is not listed. -/
def base3_15614 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 5}, {0, 2, 5}, {3, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 2, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_15614_nz : NeZero base3_15614.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_15614_U : List (Fin base3_15614.n × Fin base3_15614.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base3_15614_unknowns : base3_15614.unknownList = base3_15614_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_15614_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 3), 1), (.pos (.floor {1, 2} [0, 2, 3, 8]), 1),
    (.pos (.floor {2, 3} [0, 3, 4, 9]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 5), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.pair 3 6 (none : Option (Fin 14))), 1), (.pos (.sees 0 5 [6, 11, 12, 13]), 1),
    (.pos (.sees 3 0 [1, 7, 12]), 1), (.pos (.sees 3 4 [5, 10, 11, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_15614_leafM : List (List ℕ) :=
  [[], [], [269], [537], [], [], [], [], [14400], [4226], [11296]]

/-- The masks are those of the entries. -/
theorem base3_15614_leafM_ok : base3_15614_leafM = base3_15614_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_15614_plainE : base3_15614.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_15614_inj : Function.Injective base3_15614.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_15614_ok : Leaf.okPart base3_15614 [] base3_15614_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_15614_chunk0 : Leaf.unkPartM base3_15614_leaf base3_15614_leafM (List.take 32 base3_15614_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_15614_chunk1 : Leaf.unkPartM base3_15614_leaf base3_15614_leafM (List.take 32 (List.drop 32 base3_15614_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_15614_chunk2 : Leaf.unkPartM base3_15614_leaf base3_15614_leafM (List.take 32 (List.drop 64 base3_15614_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_15614_chunk3 : Leaf.unkPartM base3_15614_leaf base3_15614_leafM (List.take 32 (List.drop 96 base3_15614_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_15614_rest : Leaf.restPart base3_15614 base3_15614_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_15614_checked : Leaf.check base3_15614 [] base3_15614_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_15614) (ok := base3_15614_leaf) (chunks := [(List.take 32 base3_15614_U), (List.take 32 (List.drop 32 base3_15614_U)), (List.take 32 (List.drop 64 base3_15614_U)), (List.take 32 (List.drop 96 base3_15614_U))]) base3_15614_ok rfl ?_ base3_15614_leafM_ok ?_ base3_15614_rest
  · rw [base3_15614_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15614_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15614_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15614_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_15614_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15615. A private group that is empty is not listed. -/
def base3_15615 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 5}, {0, 3, 5}, {0, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 2, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_15615_nz : NeZero base3_15615.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_15615_U : List (Fin base3_15615.n × Fin base3_15615.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base3_15615_unknowns : base3_15615.unknownList = base3_15615_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_15615_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 10), (.pos (.cap 1), 2), (.pos (.cap 2), 6),
    (.pos (.cap 3), 2), (.pos (.cap 4), 3), (.pos (.cap 5), 1),
    (.pos (.cap 6), 1), (.pos (.paircap 7 9), 1), (.pos (.floor {0, 1} [0, 1, 2, 7]), 4),
    (.pos (.floor {1, 2} [0, 2, 3, 8]), 3), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 2), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 2),
    (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 11, 13]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 9]), 3), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 10]), 2),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 9, 10]), 1), (.pos (.floor {0, 2, 3, 5} [0, 1, 3, 4, 6, 9, 12]), 1), (.pos (.floor {0, 3, 4, 5} [0, 1, 4, 5, 6, 10, 11, 12, 13]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 5), 3), (.pos (.contact 0 6), 3),
    (.pos (.nosilent 0 7 1 2), 2), (.pos (.pair 1 3 (none : Option (Fin 14))), 1), (.pos (.pair 1 5 (none : Option (Fin 14))), 1),
    (.pos (.pair 2 5 (none : Option (Fin 14))), 2), (.pos (.pair 2 6 (none : Option (Fin 14))), 2), (.pos (.pair 3 5 (none : Option (Fin 14))), 1),
    (.pos (.pair 3 6 (none : Option (Fin 14))), 1), (.pos (.sees 0 2 [3, 8, 9]), 2), (.pos (.sees 0 3 [4, 9, 10, 12]), 3),
    (.pos (.sees 0 4 [5, 10, 11, 13]), 3), (.pos (.sees 0 5 [6, 11, 12, 13]), 5), (.pos (.sees 1 3 [4, 9, 10, 12]), 1),
    (.pos (.sees 2 3 [4, 9, 10, 12]), 2), (.pos (.sees 2 4 [5, 10, 11, 13]), 2), (.pos (.sees 2 5 [6, 11, 12, 13]), 4),
    (.pos (.sees 3 4 [5, 10, 11, 13]), 1), (.pos (.sees 3 5 [6, 11, 12, 13]), 1), (.pos (.sees 4 5 [6, 11, 12, 13]), 2),
    (.pos (.sees 5 1 [2, 7, 8]), 1), (.pos (.sees 6 1 [2, 7, 8]), 1), (.pos (.sees 9 1 [2, 7, 8]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_15615_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [135], [269], [399], [151], [10339], [797], [1077], [1593], [4699], [15475], [], [], [], [], [], [], [], [], [], [], [776], [5648], [11296], [14400], [5648], [5648], [11296], [14400], [11296], [14400], [14400], [388], [388], [388]]

/-- The masks are those of the entries. -/
theorem base3_15615_leafM_ok : base3_15615_leafM = base3_15615_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_15615_plainE : base3_15615.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_15615_inj : Function.Injective base3_15615.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_15615_ok : Leaf.okPart base3_15615 [] base3_15615_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_15615_chunk0 : Leaf.unkPartM base3_15615_leaf base3_15615_leafM (List.take 32 base3_15615_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_15615_chunk1 : Leaf.unkPartM base3_15615_leaf base3_15615_leafM (List.take 32 (List.drop 32 base3_15615_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_15615_chunk2 : Leaf.unkPartM base3_15615_leaf base3_15615_leafM (List.take 32 (List.drop 64 base3_15615_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_15615_chunk3 : Leaf.unkPartM base3_15615_leaf base3_15615_leafM (List.take 32 (List.drop 96 base3_15615_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_15615_rest : Leaf.restPart base3_15615 base3_15615_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_15615_checked : Leaf.check base3_15615 [] base3_15615_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_15615) (ok := base3_15615_leaf) (chunks := [(List.take 32 base3_15615_U), (List.take 32 (List.drop 32 base3_15615_U)), (List.take 32 (List.drop 64 base3_15615_U)), (List.take 32 (List.drop 96 base3_15615_U))]) base3_15615_ok rfl ?_ base3_15615_leafM_ok ?_ base3_15615_rest
  · rw [base3_15615_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15615_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15615_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15615_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_15615_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15616. A private group that is empty is not listed. -/
def base3_15616 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 5}, {0, 3, 5}, {3, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 2, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_15616_nz : NeZero base3_15616.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_15616_U : List (Fin base3_15616.n × Fin base3_15616.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base3_15616_unknowns : base3_15616.unknownList = base3_15616_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_15616_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 2), 2), (.pos (.cap 4), 2),
    (.pos (.cap 6), 1), (.pos (.floor {0, 1} [0, 1, 2, 7]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 9]), 2),
    (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 10]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 10, 11, 13]), 1), (.pos (.floor {0, 1, 3, 5} [0, 1, 2, 4, 6, 7, 12]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.pair 2 6 (none : Option (Fin 14))), 1), (.pos (.sees 0 2 [3, 8, 9]), 1), (.pos (.sees 0 5 [6, 11, 12, 13]), 2),
    (.pos (.sees 2 4 [5, 10, 11, 13]), 1), (.pos (.sees 2 5 [6, 11, 12, 13]), 1), (.pos (.sees 4 0 [1, 7, 12]), 1),
    (.pos (.sees 4 5 [6, 11, 12, 13]), 1), (.pos (.sees 6 2 [3, 8, 9]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_15616_leafM : List (List ℕ) :=
  [[], [], [], [], [135], [797], [1077], [11377], [4311], [], [], [], [], [776], [14400], [11296], [14400], [4226], [14400], [776]]

/-- The masks are those of the entries. -/
theorem base3_15616_leafM_ok : base3_15616_leafM = base3_15616_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_15616_plainE : base3_15616.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_15616_inj : Function.Injective base3_15616.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_15616_ok : Leaf.okPart base3_15616 [] base3_15616_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_15616_chunk0 : Leaf.unkPartM base3_15616_leaf base3_15616_leafM (List.take 32 base3_15616_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_15616_chunk1 : Leaf.unkPartM base3_15616_leaf base3_15616_leafM (List.take 32 (List.drop 32 base3_15616_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_15616_chunk2 : Leaf.unkPartM base3_15616_leaf base3_15616_leafM (List.take 32 (List.drop 64 base3_15616_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_15616_chunk3 : Leaf.unkPartM base3_15616_leaf base3_15616_leafM (List.take 32 (List.drop 96 base3_15616_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_15616_rest : Leaf.restPart base3_15616 base3_15616_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_15616_checked : Leaf.check base3_15616 [] base3_15616_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_15616) (ok := base3_15616_leaf) (chunks := [(List.take 32 base3_15616_U), (List.take 32 (List.drop 32 base3_15616_U)), (List.take 32 (List.drop 64 base3_15616_U)), (List.take 32 (List.drop 96 base3_15616_U))]) base3_15616_ok rfl ?_ base3_15616_leafM_ok ?_ base3_15616_rest
  · rw [base3_15616_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15616_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15616_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15616_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_15616_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15617. A private group that is empty is not listed. -/
def base3_15617 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 5}, {0, 4, 5}, {3, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 2, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_15617_nz : NeZero base3_15617.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_15617_U : List (Fin base3_15617.n × Fin base3_15617.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base3_15617_unknowns : base3_15617.unknownList = base3_15617_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_15617_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 3), 1), (.pos (.cap 5), 1), (.pos (.paircap 7 9), 1),
    (.pos (.floor {0, 1} [0, 1, 2, 7]), 1), (.pos (.floor {1, 2} [0, 2, 3, 8]), 1), (.pos (.floor {2, 3} [0, 3, 4, 9]), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 1), (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 11, 12]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 10]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 5), 2), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.pair 1 3 (none : Option (Fin 14))), 1), (.pos (.pair 2 5 (none : Option (Fin 14))), 1), (.pos (.pair 3 6 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 2 [3, 8, 9]), 1), (.pos (.sees 0 3 [4, 9, 10, 13]), 1), (.pos (.sees 0 5 [6, 11, 12, 13]), 2),
    (.pos (.sees 1 3 [4, 9, 10, 13]), 1), (.pos (.sees 2 5 [6, 11, 12, 13]), 1), (.pos (.sees 3 4 [5, 10, 11, 12, 13]), 1),
    (.pos (.sees 5 0 [1, 7, 12]), 1), (.pos (.sees 5 2 [3, 8, 9]), 1), (.pos (.sees 9 1 [2, 7, 8]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_15617_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [135], [269], [537], [399], [6243], [1077], [], [], [], [], [], [], [776], [9744], [14400], [9744], [14400], [15392], [4226], [776], [388]]

/-- The masks are those of the entries. -/
theorem base3_15617_leafM_ok : base3_15617_leafM = base3_15617_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_15617_plainE : base3_15617.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_15617_inj : Function.Injective base3_15617.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_15617_ok : Leaf.okPart base3_15617 [] base3_15617_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_15617_chunk0 : Leaf.unkPartM base3_15617_leaf base3_15617_leafM (List.take 32 base3_15617_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_15617_chunk1 : Leaf.unkPartM base3_15617_leaf base3_15617_leafM (List.take 32 (List.drop 32 base3_15617_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_15617_chunk2 : Leaf.unkPartM base3_15617_leaf base3_15617_leafM (List.take 32 (List.drop 64 base3_15617_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_15617_chunk3 : Leaf.unkPartM base3_15617_leaf base3_15617_leafM (List.take 32 (List.drop 96 base3_15617_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_15617_chunk4 : Leaf.unkPartM base3_15617_leaf base3_15617_leafM (List.take 32 (List.drop 128 base3_15617_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_15617_rest : Leaf.restPart base3_15617 base3_15617_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_15617_checked : Leaf.check base3_15617 [] base3_15617_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_15617) (ok := base3_15617_leaf) (chunks := [(List.take 32 base3_15617_U), (List.take 32 (List.drop 32 base3_15617_U)), (List.take 32 (List.drop 64 base3_15617_U)), (List.take 32 (List.drop 96 base3_15617_U)), (List.take 32 (List.drop 128 base3_15617_U))]) base3_15617_ok rfl ?_ base3_15617_leafM_ok ?_ base3_15617_rest
  · rw [base3_15617_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15617_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15617_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15617_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15617_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_15617_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15618. A private group that is empty is not listed. -/
def base3_15618 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {2, 3}, {4, 5}, {0, 1, 3}, {3, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 2, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_15618_nz : NeZero base3_15618.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_15618_U : List (Fin base3_15618.n × Fin base3_15618.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (6 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (8 : Fin 13))]

theorem base3_15618_unknowns : base3_15618.unknownList = base3_15618_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_15618_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 1), (.pos (.cap 4), 1),
    (.pos (.paircap 5 6), 1), (.pos (.floor {1, 4} [0, 2, 5]), 1), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 11]), 1),
    (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 9]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 10, 12]), 1), (.pos (.contact 0 1), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.sees 0 2 [3, 8, 9]), 1), (.pos (.sees 0 5 [6, 10, 12]), 1),
    (.pos (.sees 2 5 [6, 10, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_15618_leafM : List (List ℕ) :=
  [[], [], [], [], [37], [2199], [797], [5233], [], [], [776], [5184], [5184]]

/-- The masks are those of the entries. -/
theorem base3_15618_leafM_ok : base3_15618_leafM = base3_15618_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_15618_plainE : base3_15618.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_15618_inj : Function.Injective base3_15618.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_15618_ok : Leaf.okPart base3_15618 [] base3_15618_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_15618_chunk0 : Leaf.unkPartM base3_15618_leaf base3_15618_leafM (List.take 32 base3_15618_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_15618_chunk1 : Leaf.unkPartM base3_15618_leaf base3_15618_leafM (List.take 32 (List.drop 32 base3_15618_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_15618_chunk2 : Leaf.unkPartM base3_15618_leaf base3_15618_leafM (List.take 32 (List.drop 64 base3_15618_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_15618_chunk3 : Leaf.unkPartM base3_15618_leaf base3_15618_leafM (List.take 32 (List.drop 96 base3_15618_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_15618_rest : Leaf.restPart base3_15618 base3_15618_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_15618_checked : Leaf.check base3_15618 [] base3_15618_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_15618) (ok := base3_15618_leaf) (chunks := [(List.take 32 base3_15618_U), (List.take 32 (List.drop 32 base3_15618_U)), (List.take 32 (List.drop 64 base3_15618_U)), (List.take 32 (List.drop 96 base3_15618_U))]) base3_15618_ok rfl ?_ base3_15618_leafM_ok ?_ base3_15618_rest
  · rw [base3_15618_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15618_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15618_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15618_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_15618_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15619. A private group that is empty is not listed. -/
def base3_15619 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {2, 3}, {4, 5}, {0, 2, 3}, {3, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 2, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_15619_nz : NeZero base3_15619.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_15619_U : List (Fin base3_15619.n × Fin base3_15619.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (6 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (8 : Fin 13))]

theorem base3_15619_unknowns : base3_15619.unknownList = base3_15619_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_15619_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 1), 1), (.pos (.cap 3), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 9, 11]), 1), (.pos (.contact 0 5), 1),
    (.pos (.pair 1 6 (none : Option (Fin 13))), 1), (.pos (.pair 3 5 (none : Option (Fin 13))), 1), (.pos (.sees 0 5 [6, 10, 12]), 1),
    (.pos (.sees 1 4 [5, 10, 12]), 1), (.pos (.sees 3 5 [6, 10, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_15619_leafM : List (List ℕ) :=
  [[], [], [], [399], [2587], [], [], [], [5184], [5152], [5184]]

/-- The masks are those of the entries. -/
theorem base3_15619_leafM_ok : base3_15619_leafM = base3_15619_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_15619_plainE : base3_15619.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_15619_inj : Function.Injective base3_15619.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_15619_ok : Leaf.okPart base3_15619 [] base3_15619_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_15619_chunk0 : Leaf.unkPartM base3_15619_leaf base3_15619_leafM (List.take 32 base3_15619_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_15619_chunk1 : Leaf.unkPartM base3_15619_leaf base3_15619_leafM (List.take 32 (List.drop 32 base3_15619_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_15619_chunk2 : Leaf.unkPartM base3_15619_leaf base3_15619_leafM (List.take 32 (List.drop 64 base3_15619_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_15619_chunk3 : Leaf.unkPartM base3_15619_leaf base3_15619_leafM (List.take 32 (List.drop 96 base3_15619_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_15619_rest : Leaf.restPart base3_15619 base3_15619_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_15619_checked : Leaf.check base3_15619 [] base3_15619_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_15619) (ok := base3_15619_leaf) (chunks := [(List.take 32 base3_15619_U), (List.take 32 (List.drop 32 base3_15619_U)), (List.take 32 (List.drop 64 base3_15619_U)), (List.take 32 (List.drop 96 base3_15619_U))]) base3_15619_ok rfl ?_ base3_15619_leafM_ok ?_ base3_15619_rest
  · rw [base3_15619_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15619_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15619_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_15619_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_15619_chunk3

end Erdos151
