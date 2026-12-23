import MathProofs.Erdos151.RamseyClassFast

/-! Representatives 12700 to 12719 of the count triple (7, 19, 37) at 131 edges.
Every representative is a configuration with one leaf whose certificate the kernel
checks in parts: the entries, the unknowns in chunks (by the values of their positions and
the bit masks of their lists), and the remaining conditions. The unknowns are listed once;
the chunks are cuts of that list. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
representative 12700. A private group that is empty is not listed. -/
def base3_12700 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 5}, {2, 4}, {3, 4}, {3, 5}, {4, 5}, {0, 2, 3}, {1, 2, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_12700_nz : NeZero base3_12700.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_12700_U : List (Fin base3_12700.n × Fin base3_12700.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (8 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (14 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (8 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (1 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (7 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (14 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (13 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (6 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (12 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (5 : Fin 15)), ((14 : Fin 15), (10 : Fin 15))]

theorem base3_12700_unknowns : base3_12700.unknownList = base3_12700_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_12700_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 5), 1), (.pos (.floor {2, 4} [0, 3, 5, 9]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 10]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.pair 2 5 (none : Option (Fin 15))), 1), (.pos (.sees 0 5 [6, 8, 11, 12, 14]), 1),
    (.pos (.sees 5 0 [1, 7, 13]), 1), (.pos (.sees 5 5 [6, 8, 11, 12, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_12700_leafM : List (List ℕ) :=
  [[], [], [553], [1073], [], [], [], [], [22848], [8322], [22848]]

/-- The masks are those of the entries. -/
theorem base3_12700_leafM_ok : base3_12700_leafM = base3_12700_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_12700_plainE : base3_12700.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_12700_inj : Function.Injective base3_12700.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_12700_ok : Leaf.okPart base3_12700 [] base3_12700_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_12700_chunk0 : Leaf.unkPartM base3_12700_leaf base3_12700_leafM (List.take 32 base3_12700_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_12700_chunk1 : Leaf.unkPartM base3_12700_leaf base3_12700_leafM (List.take 32 (List.drop 32 base3_12700_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_12700_chunk2 : Leaf.unkPartM base3_12700_leaf base3_12700_leafM (List.take 32 (List.drop 64 base3_12700_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_12700_chunk3 : Leaf.unkPartM base3_12700_leaf base3_12700_leafM (List.take 32 (List.drop 96 base3_12700_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_12700_chunk4 : Leaf.unkPartM base3_12700_leaf base3_12700_leafM (List.take 32 (List.drop 128 base3_12700_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_12700_rest : Leaf.restPart base3_12700 base3_12700_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_12700_checked : Leaf.check base3_12700 [] base3_12700_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_12700) (ok := base3_12700_leaf) (chunks := [(List.take 32 base3_12700_U), (List.take 32 (List.drop 32 base3_12700_U)), (List.take 32 (List.drop 64 base3_12700_U)), (List.take 32 (List.drop 96 base3_12700_U)), (List.take 32 (List.drop 128 base3_12700_U))]) base3_12700_ok rfl ?_ base3_12700_leafM_ok ?_ base3_12700_rest
  · rw [base3_12700_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12700_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12700_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12700_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12700_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_12700_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 12701. A private group that is empty is not listed. -/
def base3_12701 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 5}, {2, 5}, {3, 4}, {4, 5}, {0, 2, 3}, {1, 2, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 2, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_12701_nz : NeZero base3_12701.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_12701_U : List (Fin base3_12701.n × Fin base3_12701.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (10 : Fin 14))]

theorem base3_12701_unknowns : base3_12701.unknownList = base3_12701_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_12701_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 3), 1), (.pos (.cap 4), 1),
    (.pos (.cap 6), 1), (.pos (.cap 9), 1), (.pos (.floor {3, 4} [0, 4, 5, 10]), 1),
    (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7, 12]), 1), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 8, 9, 13]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 9, 11]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 3), 1),
    (.pos (.pair 1 6 (none : Option (Fin 14))), 1), (.pos (.pair 2 4 (none : Option (Fin 14))), 1), (.pos (.sees 0 3 [4, 10, 12]), 1),
    (.pos (.sees 0 5 [6, 8, 9, 11, 13]), 1), (.pos (.sees 3 3 [4, 10, 12]), 1), (.pos (.sees 4 5 [6, 8, 9, 11, 13]), 1),
    (.pos (.sees 6 3 [4, 10, 12]), 1), (.pos (.sees 9 0 [1, 7, 12]), 1), (.pos (.sees 9 3 [4, 10, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_12701_leafM : List (List ℕ) :=
  [[], [], [], [], [], [1073], [4251], [9037], [2665], [], [], [], [], [], [5136], [11072], [5136], [11072], [5136], [4226], [5136]]

/-- The masks are those of the entries. -/
theorem base3_12701_leafM_ok : base3_12701_leafM = base3_12701_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_12701_plainE : base3_12701.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_12701_inj : Function.Injective base3_12701.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_12701_ok : Leaf.okPart base3_12701 [] base3_12701_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_12701_chunk0 : Leaf.unkPartM base3_12701_leaf base3_12701_leafM (List.take 32 base3_12701_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_12701_chunk1 : Leaf.unkPartM base3_12701_leaf base3_12701_leafM (List.take 32 (List.drop 32 base3_12701_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_12701_chunk2 : Leaf.unkPartM base3_12701_leaf base3_12701_leafM (List.take 32 (List.drop 64 base3_12701_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_12701_chunk3 : Leaf.unkPartM base3_12701_leaf base3_12701_leafM (List.take 32 (List.drop 96 base3_12701_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_12701_rest : Leaf.restPart base3_12701 base3_12701_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_12701_checked : Leaf.check base3_12701 [] base3_12701_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_12701) (ok := base3_12701_leaf) (chunks := [(List.take 32 base3_12701_U), (List.take 32 (List.drop 32 base3_12701_U)), (List.take 32 (List.drop 64 base3_12701_U)), (List.take 32 (List.drop 96 base3_12701_U))]) base3_12701_ok rfl ?_ base3_12701_leafM_ok ?_ base3_12701_rest
  · rw [base3_12701_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12701_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12701_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12701_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_12701_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 12702. A private group that is empty is not listed. -/
def base3_12702 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 5}, {3, 4}, {3, 5}, {4, 5}, {0, 2, 3}, {1, 2, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 2, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_12702_nz : NeZero base3_12702.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_12702_U : List (Fin base3_12702.n × Fin base3_12702.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base3_12702_unknowns : base3_12702.unknownList = base3_12702_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_12702_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 5), 1), (.pos (.floor {2, 4} [0, 3, 5]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 9]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.pair 5 6 (some 11 : Option (Fin 14))), 1), (.pos (.sees 0 5 [6, 8, 10, 11, 13]), 1),
    (.pos (.sees 5 0 [1, 7, 12]), 1), (.pos (.sees 5 1 [2, 8, 13]), 1), (.pos (.sees 10 4 [5, 9, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_12702_leafM : List (List ℕ) :=
  [[], [], [41], [561], [], [], [], [], [11584], [4226], [8452], [2592]]

/-- The masks are those of the entries. -/
theorem base3_12702_leafM_ok : base3_12702_leafM = base3_12702_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_12702_plainE : base3_12702.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_12702_inj : Function.Injective base3_12702.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_12702_ok : Leaf.okPart base3_12702 [] base3_12702_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_12702_chunk0 : Leaf.unkPartM base3_12702_leaf base3_12702_leafM (List.take 32 base3_12702_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_12702_chunk1 : Leaf.unkPartM base3_12702_leaf base3_12702_leafM (List.take 32 (List.drop 32 base3_12702_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_12702_chunk2 : Leaf.unkPartM base3_12702_leaf base3_12702_leafM (List.take 32 (List.drop 64 base3_12702_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_12702_chunk3 : Leaf.unkPartM base3_12702_leaf base3_12702_leafM (List.take 32 (List.drop 96 base3_12702_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_12702_rest : Leaf.restPart base3_12702 base3_12702_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_12702_checked : Leaf.check base3_12702 [] base3_12702_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_12702) (ok := base3_12702_leaf) (chunks := [(List.take 32 base3_12702_U), (List.take 32 (List.drop 32 base3_12702_U)), (List.take 32 (List.drop 64 base3_12702_U)), (List.take 32 (List.drop 96 base3_12702_U))]) base3_12702_ok rfl ?_ base3_12702_leafM_ok ?_ base3_12702_rest
  · rw [base3_12702_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12702_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12702_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12702_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_12702_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 12703. A private group that is empty is not listed. -/
def base3_12703 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 5}, {3, 4}, {4, 5}, {0, 2, 3}, {1, 2, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 2, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_12703_nz : NeZero base3_12703.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_12703_U : List (Fin base3_12703.n × Fin base3_12703.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (6 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (9 : Fin 13))]

theorem base3_12703_unknowns : base3_12703.unknownList = base3_12703_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_12703_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 5), 1), (.pos (.floor {3, 4} [0, 4, 5, 9]), 1),
    (.pos (.floor {4, 5} [0, 5, 6, 10]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.pair 3 5 (none : Option (Fin 13))), 1), (.pos (.sees 0 2 [3, 7, 11, 12]), 1), (.pos (.sees 5 0 [1, 7, 11]), 1),
    (.pos (.sees 5 1 [2, 8, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_12703_leafM : List (List ℕ) :=
  [[], [], [561], [1121], [], [], [], [6280], [2178], [4356]]

/-- The masks are those of the entries. -/
theorem base3_12703_leafM_ok : base3_12703_leafM = base3_12703_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_12703_plainE : base3_12703.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_12703_inj : Function.Injective base3_12703.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_12703_ok : Leaf.okPart base3_12703 [] base3_12703_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_12703_chunk0 : Leaf.unkPartM base3_12703_leaf base3_12703_leafM (List.take 32 base3_12703_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_12703_chunk1 : Leaf.unkPartM base3_12703_leaf base3_12703_leafM (List.take 32 (List.drop 32 base3_12703_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_12703_chunk2 : Leaf.unkPartM base3_12703_leaf base3_12703_leafM (List.take 32 (List.drop 64 base3_12703_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_12703_chunk3 : Leaf.unkPartM base3_12703_leaf base3_12703_leafM (List.take 32 (List.drop 96 base3_12703_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_12703_rest : Leaf.restPart base3_12703 base3_12703_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_12703_checked : Leaf.check base3_12703 [] base3_12703_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_12703) (ok := base3_12703_leaf) (chunks := [(List.take 32 base3_12703_U), (List.take 32 (List.drop 32 base3_12703_U)), (List.take 32 (List.drop 64 base3_12703_U)), (List.take 32 (List.drop 96 base3_12703_U))]) base3_12703_ok rfl ?_ base3_12703_leafM_ok ?_ base3_12703_rest
  · rw [base3_12703_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12703_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12703_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12703_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_12703_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 12704. A private group that is empty is not listed. -/
def base3_12704 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 5}, {3, 4}, {3, 5}, {4, 5}, {0, 2, 3}, {1, 2, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_12704_nz : NeZero base3_12704.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_12704_U : List (Fin base3_12704.n × Fin base3_12704.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base3_12704_unknowns : base3_12704.unknownList = base3_12704_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_12704_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 6), (.pos (.cap 3), 2), (.pos (.cap 4), 2),
    (.pos (.cap 5), 2), (.pos (.cap 6), 2), (.pos (.floor {0, 4} [0, 1, 5]), 1),
    (.pos (.floor {1, 4} [0, 2, 5]), 1), (.pos (.floor {3, 4} [0, 4, 5, 9]), 2), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7, 12]), 2),
    (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 8, 13]), 2), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 11]), 2), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 9, 10, 11]), 2),
    (.pos (.contact 0 1), 3), (.pos (.contact 0 2), 3), (.pos (.nosilent 0 7 1 3), 2),
    (.pos (.pair 3 5 (none : Option (Fin 14))), 1), (.pos (.pair 4 6 (some 10 : Option (Fin 14))), 2), (.pos (.sees 0 2 [3, 7, 12, 13]), 2),
    (.pos (.sees 0 3 [4, 9, 10, 12]), 2), (.pos (.sees 0 5 [6, 8, 10, 11, 13]), 2), (.pos (.sees 3 3 [4, 9, 10, 12]), 2),
    (.pos (.sees 4 1 [2, 8, 13]), 2), (.pos (.sees 5 0 [1, 7, 12]), 1), (.pos (.sees 5 1 [2, 8, 13]), 1),
    (.pos (.sees 5 2 [3, 7, 12, 13]), 1), (.pos (.sees 6 0 [1, 7, 12]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_12704_leafM : List (List ℕ) :=
  [[], [], [], [], [], [35], [37], [561], [4251], [8525], [2153], [3697], [], [], [], [], [], [12424], [5648], [11584], [5648], [8452], [4226], [8452], [12424], [4226]]

/-- The masks are those of the entries. -/
theorem base3_12704_leafM_ok : base3_12704_leafM = base3_12704_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_12704_plainE : base3_12704.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_12704_inj : Function.Injective base3_12704.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_12704_ok : Leaf.okPart base3_12704 [] base3_12704_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_12704_chunk0 : Leaf.unkPartM base3_12704_leaf base3_12704_leafM (List.take 32 base3_12704_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_12704_chunk1 : Leaf.unkPartM base3_12704_leaf base3_12704_leafM (List.take 32 (List.drop 32 base3_12704_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_12704_chunk2 : Leaf.unkPartM base3_12704_leaf base3_12704_leafM (List.take 32 (List.drop 64 base3_12704_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_12704_chunk3 : Leaf.unkPartM base3_12704_leaf base3_12704_leafM (List.take 32 (List.drop 96 base3_12704_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_12704_rest : Leaf.restPart base3_12704 base3_12704_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_12704_checked : Leaf.check base3_12704 [] base3_12704_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_12704) (ok := base3_12704_leaf) (chunks := [(List.take 32 base3_12704_U), (List.take 32 (List.drop 32 base3_12704_U)), (List.take 32 (List.drop 64 base3_12704_U)), (List.take 32 (List.drop 96 base3_12704_U))]) base3_12704_ok rfl ?_ base3_12704_leafM_ok ?_ base3_12704_rest
  · rw [base3_12704_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12704_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12704_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12704_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_12704_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 12705. A private group that is empty is not listed. -/
def base3_12705 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {1, 4}, {2, 5}, {4, 5}, {0, 2, 3}, {1, 3, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_12705_nz : NeZero base3_12705.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_12705_U : List (Fin base3_12705.n × Fin base3_12705.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base3_12705_unknowns : base3_12705.unknownList = base3_12705_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_12705_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 2), 1), (.pos (.cap 5), 1),
    (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {1, 2} [0, 2, 3]), 1), (.pos (.floor {1, 3} [0, 2, 4, 8]), 1),
    (.pos (.floor {1, 4} [0, 2, 5, 9]), 2), (.pos (.floor {2, 4} [0, 3, 5]), 1), (.pos (.floor {3, 4} [0, 4, 5]), 1),
    (.pos (.floor {4, 5} [0, 5, 6, 11]), 1), (.pos (.contact 0 1), 4), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 3), 3), (.pos (.nosilent 0 8 2 4), 2),
    (.pos (.nosilent 0 9 2 5), 2), (.pos (.sees 0 2 [3, 7, 10, 12]), 1), (.pos (.sees 0 3 [4, 8, 12, 13]), 1),
    (.pos (.sees 0 5 [6, 10, 11, 13]), 3), (.pos (.sees 2 0 [1, 7, 12]), 1), (.pos (.sees 2 5 [6, 10, 11, 13]), 1),
    (.pos (.sees 5 0 [1, 7, 12]), 1), (.pos (.sees 13 4 [5, 9, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_12705_leafM : List (List ℕ) :=
  [[], [], [], [17], [13], [277], [549], [41], [49], [2145], [], [], [], [], [], [], [5256], [12560], [11328], [4226], [11328], [4226], [2592]]

/-- The masks are those of the entries. -/
theorem base3_12705_leafM_ok : base3_12705_leafM = base3_12705_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_12705_plainE : base3_12705.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_12705_inj : Function.Injective base3_12705.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_12705_ok : Leaf.okPart base3_12705 [] base3_12705_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_12705_chunk0 : Leaf.unkPartM base3_12705_leaf base3_12705_leafM (List.take 32 base3_12705_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_12705_chunk1 : Leaf.unkPartM base3_12705_leaf base3_12705_leafM (List.take 32 (List.drop 32 base3_12705_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_12705_chunk2 : Leaf.unkPartM base3_12705_leaf base3_12705_leafM (List.take 32 (List.drop 64 base3_12705_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_12705_chunk3 : Leaf.unkPartM base3_12705_leaf base3_12705_leafM (List.take 32 (List.drop 96 base3_12705_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_12705_rest : Leaf.restPart base3_12705 base3_12705_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_12705_checked : Leaf.check base3_12705 [] base3_12705_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_12705) (ok := base3_12705_leaf) (chunks := [(List.take 32 base3_12705_U), (List.take 32 (List.drop 32 base3_12705_U)), (List.take 32 (List.drop 64 base3_12705_U)), (List.take 32 (List.drop 96 base3_12705_U))]) base3_12705_ok rfl ?_ base3_12705_leafM_ok ?_ base3_12705_rest
  · rw [base3_12705_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12705_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12705_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12705_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_12705_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 12706. A private group that is empty is not listed. -/
def base3_12706 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {1, 5}, {2, 4}, {4, 5}, {0, 2, 3}, {1, 3, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_12706_nz : NeZero base3_12706.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_12706_U : List (Fin base3_12706.n × Fin base3_12706.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (10 : Fin 14))]

theorem base3_12706_unknowns : base3_12706.unknownList = base3_12706_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_12706_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.nosilent 0 8 2 4), 1),
    (.pos (.sees 0 2 [3, 7, 10, 12]), 1), (.pos (.sees 0 5 [6, 9, 11, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_12706_leafM : List (List ℕ) :=
  [[], [17], [33], [], [], [], [5256], [10816]]

/-- The masks are those of the entries. -/
theorem base3_12706_leafM_ok : base3_12706_leafM = base3_12706_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_12706_plainE : base3_12706.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_12706_inj : Function.Injective base3_12706.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_12706_ok : Leaf.okPart base3_12706 [] base3_12706_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_12706_chunk0 : Leaf.unkPartM base3_12706_leaf base3_12706_leafM (List.take 32 base3_12706_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_12706_chunk1 : Leaf.unkPartM base3_12706_leaf base3_12706_leafM (List.take 32 (List.drop 32 base3_12706_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_12706_chunk2 : Leaf.unkPartM base3_12706_leaf base3_12706_leafM (List.take 32 (List.drop 64 base3_12706_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_12706_chunk3 : Leaf.unkPartM base3_12706_leaf base3_12706_leafM (List.take 32 (List.drop 96 base3_12706_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_12706_chunk4 : Leaf.unkPartM base3_12706_leaf base3_12706_leafM (List.take 32 (List.drop 128 base3_12706_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_12706_rest : Leaf.restPart base3_12706 base3_12706_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_12706_checked : Leaf.check base3_12706 [] base3_12706_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_12706) (ok := base3_12706_leaf) (chunks := [(List.take 32 base3_12706_U), (List.take 32 (List.drop 32 base3_12706_U)), (List.take 32 (List.drop 64 base3_12706_U)), (List.take 32 (List.drop 96 base3_12706_U)), (List.take 32 (List.drop 128 base3_12706_U))]) base3_12706_ok rfl ?_ base3_12706_leafM_ok ?_ base3_12706_rest
  · rw [base3_12706_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12706_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12706_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12706_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12706_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_12706_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 12707. A private group that is empty is not listed. -/
def base3_12707 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {2, 3}, {4, 5}, {0, 2, 3}, {1, 3, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 3, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_12707_nz : NeZero base3_12707.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_12707_U : List (Fin base3_12707.n × Fin base3_12707.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (6 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (7 : Fin 13))]

theorem base3_12707_unknowns : base3_12707.unknownList = base3_12707_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_12707_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 5 6), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.floor {4, 5} [0, 5, 6, 10]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.sees 0 3 [4, 8, 9, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_12707_leafM : List (List ℕ) :=
  [[], [], [9], [1121], [], [], [], [6928]]

/-- The masks are those of the entries. -/
theorem base3_12707_leafM_ok : base3_12707_leafM = base3_12707_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_12707_plainE : base3_12707.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_12707_inj : Function.Injective base3_12707.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_12707_ok : Leaf.okPart base3_12707 [] base3_12707_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_12707_chunk0 : Leaf.unkPartM base3_12707_leaf base3_12707_leafM (List.take 32 base3_12707_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_12707_chunk1 : Leaf.unkPartM base3_12707_leaf base3_12707_leafM (List.take 32 (List.drop 32 base3_12707_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_12707_chunk2 : Leaf.unkPartM base3_12707_leaf base3_12707_leafM (List.take 32 (List.drop 64 base3_12707_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_12707_chunk3 : Leaf.unkPartM base3_12707_leaf base3_12707_leafM (List.take 32 (List.drop 96 base3_12707_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_12707_rest : Leaf.restPart base3_12707 base3_12707_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_12707_checked : Leaf.check base3_12707 [] base3_12707_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_12707) (ok := base3_12707_leaf) (chunks := [(List.take 32 base3_12707_U), (List.take 32 (List.drop 32 base3_12707_U)), (List.take 32 (List.drop 64 base3_12707_U)), (List.take 32 (List.drop 96 base3_12707_U))]) base3_12707_ok rfl ?_ base3_12707_leafM_ok ?_ base3_12707_rest
  · rw [base3_12707_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12707_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12707_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12707_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_12707_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 12708. A private group that is empty is not listed. -/
def base3_12708 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {2, 4}, {2, 5}, {4, 5}, {0, 2, 3}, {1, 3, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_12708_nz : NeZero base3_12708.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_12708_U : List (Fin base3_12708.n × Fin base3_12708.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base3_12708_unknowns : base3_12708.unknownList = base3_12708_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_12708_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 3), 1), (.pos (.cap 5), 1),
    (.pos (.paircap 6 9), 1), (.pos (.floor {0, 2} [0, 1, 3, 7]), 1), (.pos (.floor {2, 4} [0, 3, 5, 9]), 1),
    (.pos (.floor {3, 4} [0, 4, 5]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 9, 10, 11]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 2), (.pos (.nosilent 0 7 1 3), 1), (.pos (.pair 2 3 (none : Option (Fin 14))), 1),
    (.pos (.nosilent 0 8 2 4), 1), (.pos (.sees 0 3 [4, 8, 12, 13]), 1), (.pos (.sees 0 5 [6, 10, 11, 13]), 1),
    (.pos (.sees 3 3 [4, 8, 12, 13]), 1), (.pos (.sees 5 0 [1, 7, 12]), 1), (.pos (.sees 5 1 [2, 8, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_12708_leafM : List (List ℕ) :=
  [[], [], [], [], [139], [553], [49], [3689], [], [], [], [], [], [12560], [11328], [12560], [4226], [8452]]

/-- The masks are those of the entries. -/
theorem base3_12708_leafM_ok : base3_12708_leafM = base3_12708_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_12708_plainE : base3_12708.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_12708_inj : Function.Injective base3_12708.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_12708_ok : Leaf.okPart base3_12708 [] base3_12708_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_12708_chunk0 : Leaf.unkPartM base3_12708_leaf base3_12708_leafM (List.take 32 base3_12708_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_12708_chunk1 : Leaf.unkPartM base3_12708_leaf base3_12708_leafM (List.take 32 (List.drop 32 base3_12708_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_12708_chunk2 : Leaf.unkPartM base3_12708_leaf base3_12708_leafM (List.take 32 (List.drop 64 base3_12708_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_12708_chunk3 : Leaf.unkPartM base3_12708_leaf base3_12708_leafM (List.take 32 (List.drop 96 base3_12708_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_12708_rest : Leaf.restPart base3_12708 base3_12708_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_12708_checked : Leaf.check base3_12708 [] base3_12708_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_12708) (ok := base3_12708_leaf) (chunks := [(List.take 32 base3_12708_U), (List.take 32 (List.drop 32 base3_12708_U)), (List.take 32 (List.drop 64 base3_12708_U)), (List.take 32 (List.drop 96 base3_12708_U))]) base3_12708_ok rfl ?_ base3_12708_leafM_ok ?_ base3_12708_rest
  · rw [base3_12708_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12708_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12708_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12708_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_12708_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 12709. A private group that is empty is not listed. -/
def base3_12709 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 2, 3}, {1, 3, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_12709_nz : NeZero base3_12709.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_12709_U : List (Fin base3_12709.n × Fin base3_12709.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base3_12709_unknowns : base3_12709.unknownList = base3_12709_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_12709_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.nosilent 0 8 2 4), 1),
    (.pos (.sees 0 2 [3, 7, 9, 12]), 1), (.pos (.sees 0 5 [6, 10, 11, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_12709_leafM : List (List ℕ) :=
  [[], [17], [33], [], [], [], [4744], [11328]]

/-- The masks are those of the entries. -/
theorem base3_12709_leafM_ok : base3_12709_leafM = base3_12709_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_12709_plainE : base3_12709.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_12709_inj : Function.Injective base3_12709.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_12709_ok : Leaf.okPart base3_12709 [] base3_12709_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_12709_chunk0 : Leaf.unkPartM base3_12709_leaf base3_12709_leafM (List.take 32 base3_12709_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_12709_chunk1 : Leaf.unkPartM base3_12709_leaf base3_12709_leafM (List.take 32 (List.drop 32 base3_12709_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_12709_chunk2 : Leaf.unkPartM base3_12709_leaf base3_12709_leafM (List.take 32 (List.drop 64 base3_12709_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_12709_chunk3 : Leaf.unkPartM base3_12709_leaf base3_12709_leafM (List.take 32 (List.drop 96 base3_12709_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_12709_rest : Leaf.restPart base3_12709 base3_12709_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_12709_checked : Leaf.check base3_12709 [] base3_12709_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_12709) (ok := base3_12709_leaf) (chunks := [(List.take 32 base3_12709_U), (List.take 32 (List.drop 32 base3_12709_U)), (List.take 32 (List.drop 64 base3_12709_U)), (List.take 32 (List.drop 96 base3_12709_U))]) base3_12709_ok rfl ?_ base3_12709_leafM_ok ?_ base3_12709_rest
  · rw [base3_12709_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12709_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12709_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12709_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_12709_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 12710. A private group that is empty is not listed. -/
def base3_12710 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {2, 4}, {4, 5}, {0, 2, 3}, {1, 3, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 3, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_12710_nz : NeZero base3_12710.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_12710_U : List (Fin base3_12710.n × Fin base3_12710.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (6 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (9 : Fin 13))]

theorem base3_12710_unknowns : base3_12710.unknownList = base3_12710_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_12710_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 5 6), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.floor {4, 5} [0, 5, 6, 10]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.sees 0 3 [4, 8, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_12710_leafM : List (List ℕ) :=
  [[], [], [9], [1121], [], [], [], [6416]]

/-- The masks are those of the entries. -/
theorem base3_12710_leafM_ok : base3_12710_leafM = base3_12710_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_12710_plainE : base3_12710.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_12710_inj : Function.Injective base3_12710.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_12710_ok : Leaf.okPart base3_12710 [] base3_12710_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_12710_chunk0 : Leaf.unkPartM base3_12710_leaf base3_12710_leafM (List.take 32 base3_12710_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_12710_chunk1 : Leaf.unkPartM base3_12710_leaf base3_12710_leafM (List.take 32 (List.drop 32 base3_12710_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_12710_chunk2 : Leaf.unkPartM base3_12710_leaf base3_12710_leafM (List.take 32 (List.drop 64 base3_12710_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_12710_chunk3 : Leaf.unkPartM base3_12710_leaf base3_12710_leafM (List.take 32 (List.drop 96 base3_12710_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_12710_rest : Leaf.restPart base3_12710 base3_12710_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_12710_checked : Leaf.check base3_12710 [] base3_12710_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_12710) (ok := base3_12710_leaf) (chunks := [(List.take 32 base3_12710_U), (List.take 32 (List.drop 32 base3_12710_U)), (List.take 32 (List.drop 64 base3_12710_U)), (List.take 32 (List.drop 96 base3_12710_U))]) base3_12710_ok rfl ?_ base3_12710_leafM_ok ?_ base3_12710_rest
  · rw [base3_12710_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12710_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12710_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12710_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_12710_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 12711. A private group that is empty is not listed. -/
def base3_12711 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {2, 5}, {3, 4}, {4, 5}, {0, 2, 3}, {1, 3, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_12711_nz : NeZero base3_12711.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_12711_U : List (Fin base3_12711.n × Fin base3_12711.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base3_12711_unknowns : base3_12711.unknownList = base3_12711_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_12711_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 3), 1), (.pos (.cap 4), 1),
    (.pos (.cap 5), 1), (.pos (.floor {2} [0, 3]), 2), (.pos (.floor {1, 3} [0, 2, 4, 8]), 1),
    (.pos (.floor {2, 4} [0, 3, 5]), 1), (.pos (.floor {3, 4} [0, 4, 5, 10]), 2), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7, 12]), 1),
    (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 9, 11]), 1), (.pos (.contact 0 1), 3), (.pos (.contact 0 2), 3),
    (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 3), 3), (.pos (.pair 2 3 (none : Option (Fin 14))), 1),
    (.pos (.nosilent 0 8 2 4), 2), (.pos (.sees 0 3 [4, 8, 10, 12, 13]), 1), (.pos (.sees 0 5 [6, 9, 11, 13]), 3),
    (.pos (.sees 3 3 [4, 8, 10, 12, 13]), 1), (.pos (.sees 4 5 [6, 9, 11, 13]), 1), (.pos (.sees 5 0 [1, 7, 12]), 1),
    (.pos (.sees 5 1 [2, 8, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_12711_leafM : List (List ℕ) :=
  [[], [], [], [], [9], [277], [41], [1073], [4251], [2665], [], [], [], [], [], [], [13584], [10816], [13584], [10816], [4226], [8452]]

/-- The masks are those of the entries. -/
theorem base3_12711_leafM_ok : base3_12711_leafM = base3_12711_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_12711_plainE : base3_12711.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_12711_inj : Function.Injective base3_12711.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_12711_ok : Leaf.okPart base3_12711 [] base3_12711_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_12711_chunk0 : Leaf.unkPartM base3_12711_leaf base3_12711_leafM (List.take 32 base3_12711_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_12711_chunk1 : Leaf.unkPartM base3_12711_leaf base3_12711_leafM (List.take 32 (List.drop 32 base3_12711_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_12711_chunk2 : Leaf.unkPartM base3_12711_leaf base3_12711_leafM (List.take 32 (List.drop 64 base3_12711_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_12711_chunk3 : Leaf.unkPartM base3_12711_leaf base3_12711_leafM (List.take 32 (List.drop 96 base3_12711_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_12711_rest : Leaf.restPart base3_12711 base3_12711_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_12711_checked : Leaf.check base3_12711 [] base3_12711_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_12711) (ok := base3_12711_leaf) (chunks := [(List.take 32 base3_12711_U), (List.take 32 (List.drop 32 base3_12711_U)), (List.take 32 (List.drop 64 base3_12711_U)), (List.take 32 (List.drop 96 base3_12711_U))]) base3_12711_ok rfl ?_ base3_12711_leafM_ok ?_ base3_12711_rest
  · rw [base3_12711_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12711_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12711_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12711_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_12711_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 12712. A private group that is empty is not listed. -/
def base3_12712 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {2, 5}, {4, 5}, {0, 2, 3}, {1, 3, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 3, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_12712_nz : NeZero base3_12712.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_12712_U : List (Fin base3_12712.n × Fin base3_12712.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (6 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (7 : Fin 13))]

theorem base3_12712_unknowns : base3_12712.unknownList = base3_12712_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_12712_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 5 6), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.floor {4, 5} [0, 5, 6, 10]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.sees 0 3 [4, 8, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_12712_leafM : List (List ℕ) :=
  [[], [], [9], [1121], [], [], [], [6416]]

/-- The masks are those of the entries. -/
theorem base3_12712_leafM_ok : base3_12712_leafM = base3_12712_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_12712_plainE : base3_12712.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_12712_inj : Function.Injective base3_12712.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_12712_ok : Leaf.okPart base3_12712 [] base3_12712_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_12712_chunk0 : Leaf.unkPartM base3_12712_leaf base3_12712_leafM (List.take 32 base3_12712_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_12712_chunk1 : Leaf.unkPartM base3_12712_leaf base3_12712_leafM (List.take 32 (List.drop 32 base3_12712_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_12712_chunk2 : Leaf.unkPartM base3_12712_leaf base3_12712_leafM (List.take 32 (List.drop 64 base3_12712_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_12712_chunk3 : Leaf.unkPartM base3_12712_leaf base3_12712_leafM (List.take 32 (List.drop 96 base3_12712_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_12712_rest : Leaf.restPart base3_12712 base3_12712_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_12712_checked : Leaf.check base3_12712 [] base3_12712_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_12712) (ok := base3_12712_leaf) (chunks := [(List.take 32 base3_12712_U), (List.take 32 (List.drop 32 base3_12712_U)), (List.take 32 (List.drop 64 base3_12712_U)), (List.take 32 (List.drop 96 base3_12712_U))]) base3_12712_ok rfl ?_ base3_12712_leafM_ok ?_ base3_12712_rest
  · rw [base3_12712_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12712_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12712_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12712_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_12712_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 12713. A private group that is empty is not listed. -/
def base3_12713 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 4}, {1, 5}, {2, 3}, {4, 5}, {0, 2, 3}, {1, 3, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_12713_nz : NeZero base3_12713.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_12713_U : List (Fin base3_12713.n × Fin base3_12713.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base3_12713_unknowns : base3_12713.unknownList = base3_12713_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_12713_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 2), 1), (.pos (.cap 5), 1),
    (.pos (.paircap 6 8), 1), (.pos (.floor {0, 1} [0, 1, 2]), 1), (.pos (.floor {0, 4} [0, 1, 5]), 1),
    (.pos (.floor {1, 3} [0, 2, 4]), 1), (.pos (.floor {1, 4} [0, 2, 5, 8]), 1), (.pos (.floor {3, 4} [0, 4, 5]), 1),
    (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 8, 9, 11]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.nosilent 0 8 2 5), 1), (.pos (.sees 0 2 [3, 7, 10, 12]), 2),
    (.pos (.sees 0 3 [4, 10, 12, 13]), 1), (.pos (.sees 0 5 [6, 9, 11, 13]), 2), (.pos (.sees 2 2 [3, 7, 10, 12]), 1),
    (.pos (.sees 5 2 [3, 7, 10, 12]), 1), (.pos (.sees 13 4 [5, 8, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_12713_leafM : List (List ℕ) :=
  [[], [], [], [], [7], [35], [21], [293], [49], [2917], [], [], [], [], [5256], [13328], [10816], [5256], [5256], [2336]]

/-- The masks are those of the entries. -/
theorem base3_12713_leafM_ok : base3_12713_leafM = base3_12713_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_12713_plainE : base3_12713.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_12713_inj : Function.Injective base3_12713.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_12713_ok : Leaf.okPart base3_12713 [] base3_12713_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_12713_chunk0 : Leaf.unkPartM base3_12713_leaf base3_12713_leafM (List.take 32 base3_12713_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_12713_chunk1 : Leaf.unkPartM base3_12713_leaf base3_12713_leafM (List.take 32 (List.drop 32 base3_12713_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_12713_chunk2 : Leaf.unkPartM base3_12713_leaf base3_12713_leafM (List.take 32 (List.drop 64 base3_12713_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_12713_chunk3 : Leaf.unkPartM base3_12713_leaf base3_12713_leafM (List.take 32 (List.drop 96 base3_12713_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_12713_chunk4 : Leaf.unkPartM base3_12713_leaf base3_12713_leafM (List.take 32 (List.drop 128 base3_12713_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_12713_rest : Leaf.restPart base3_12713 base3_12713_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_12713_checked : Leaf.check base3_12713 [] base3_12713_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_12713) (ok := base3_12713_leaf) (chunks := [(List.take 32 base3_12713_U), (List.take 32 (List.drop 32 base3_12713_U)), (List.take 32 (List.drop 64 base3_12713_U)), (List.take 32 (List.drop 96 base3_12713_U)), (List.take 32 (List.drop 128 base3_12713_U))]) base3_12713_ok rfl ?_ base3_12713_leafM_ok ?_ base3_12713_rest
  · rw [base3_12713_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12713_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12713_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12713_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12713_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_12713_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 12714. A private group that is empty is not listed. -/
def base3_12714 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 4}, {1, 5}, {2, 4}, {3, 5}, {4, 5}, {0, 2, 3}, {1, 3, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_12714_nz : NeZero base3_12714.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_12714_U : List (Fin base3_12714.n × Fin base3_12714.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (8 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (14 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (8 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (1 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (7 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (14 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (13 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (6 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (12 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (5 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (10 : Fin 15))]

theorem base3_12714_unknowns : base3_12714.unknownList = base3_12714_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_12714_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 5), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.floor {1, 4} [0, 2, 5, 8]), 1), (.pos (.floor {2, 4} [0, 3, 5, 10]), 1), (.pos (.floor {3, 4} [0, 4, 5]), 1),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 3), 1),
    (.pos (.nosilent 0 8 2 5), 1), (.pos (.sees 0 2 [3, 7, 10, 13]), 1), (.pos (.sees 0 5 [6, 9, 11, 12, 14]), 2),
    (.pos (.sees 5 0 [1, 7, 13]), 1), (.pos (.sees 5 5 [6, 9, 11, 12, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_12714_leafM : List (List ℕ) :=
  [[], [], [17], [293], [1065], [49], [], [], [], [], [9352], [23104], [8322], [23104]]

/-- The masks are those of the entries. -/
theorem base3_12714_leafM_ok : base3_12714_leafM = base3_12714_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_12714_plainE : base3_12714.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_12714_inj : Function.Injective base3_12714.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_12714_ok : Leaf.okPart base3_12714 [] base3_12714_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_12714_chunk0 : Leaf.unkPartM base3_12714_leaf base3_12714_leafM (List.take 32 base3_12714_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_12714_chunk1 : Leaf.unkPartM base3_12714_leaf base3_12714_leafM (List.take 32 (List.drop 32 base3_12714_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_12714_chunk2 : Leaf.unkPartM base3_12714_leaf base3_12714_leafM (List.take 32 (List.drop 64 base3_12714_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_12714_chunk3 : Leaf.unkPartM base3_12714_leaf base3_12714_leafM (List.take 32 (List.drop 96 base3_12714_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_12714_chunk4 : Leaf.unkPartM base3_12714_leaf base3_12714_leafM (List.take 32 (List.drop 128 base3_12714_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_12714_rest : Leaf.restPart base3_12714 base3_12714_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_12714_checked : Leaf.check base3_12714 [] base3_12714_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_12714) (ok := base3_12714_leaf) (chunks := [(List.take 32 base3_12714_U), (List.take 32 (List.drop 32 base3_12714_U)), (List.take 32 (List.drop 64 base3_12714_U)), (List.take 32 (List.drop 96 base3_12714_U)), (List.take 32 (List.drop 128 base3_12714_U))]) base3_12714_ok rfl ?_ base3_12714_leafM_ok ?_ base3_12714_rest
  · rw [base3_12714_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12714_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12714_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12714_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12714_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_12714_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 12715. A private group that is empty is not listed. -/
def base3_12715 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 4}, {1, 5}, {2, 5}, {3, 4}, {4, 5}, {0, 2, 3}, {1, 3, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_12715_nz : NeZero base3_12715.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_12715_U : List (Fin base3_12715.n × Fin base3_12715.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (8 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (14 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (8 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (1 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (7 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (13 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (6 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (12 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (5 : Fin 15)), ((14 : Fin 15), (7 : Fin 15))]

theorem base3_12715_unknowns : base3_12715.unknownList = base3_12715_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_12715_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 5), (.pos (.cap 5), 3), (.pos (.cap 6), 1),
    (.pos (.cap 12), 1), (.pos (.floor {2} [0, 3]), 2), (.pos (.floor {1, 4} [0, 2, 5, 8]), 2),
    (.pos (.floor {2, 4} [0, 3, 5]), 1), (.pos (.floor {3, 4} [0, 4, 5, 11]), 2), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 8, 9, 12]), 1),
    (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 10, 12]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 11, 12]), 1), (.pos (.contact 0 1), 5),
    (.pos (.contact 0 2), 2), (.pos (.nosilent 0 7 1 3), 4), (.pos (.pair 1 5 (none : Option (Fin 15))), 1),
    (.pos (.nosilent 0 8 2 5), 2), (.pos (.sees 0 2 [3, 7, 10, 13]), 1), (.pos (.sees 0 3 [4, 11, 13, 14]), 2),
    (.pos (.sees 0 5 [6, 9, 10, 12, 14]), 3), (.pos (.sees 5 0 [1, 7, 13]), 2), (.pos (.sees 5 2 [3, 7, 10, 13]), 1),
    (.pos (.sees 5 5 [6, 9, 10, 12, 14]), 1), (.pos (.sees 6 0 [1, 7, 13]), 1), (.pos (.sees 12 0 [1, 7, 13]), 1),
    (.pos (.sees 14 4 [5, 8, 11, 12]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_12715_leafM : List (List ℕ) :=
  [[], [], [], [], [9], [293], [41], [2097], [4965], [5225], [6257], [], [], [], [], [], [9352], [26640], [22080], [8322], [9352], [22080], [8322], [8322], [6432]]

/-- The masks are those of the entries. -/
theorem base3_12715_leafM_ok : base3_12715_leafM = base3_12715_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_12715_plainE : base3_12715.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_12715_inj : Function.Injective base3_12715.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_12715_ok : Leaf.okPart base3_12715 [] base3_12715_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_12715_chunk0 : Leaf.unkPartM base3_12715_leaf base3_12715_leafM (List.take 32 base3_12715_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_12715_chunk1 : Leaf.unkPartM base3_12715_leaf base3_12715_leafM (List.take 32 (List.drop 32 base3_12715_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_12715_chunk2 : Leaf.unkPartM base3_12715_leaf base3_12715_leafM (List.take 32 (List.drop 64 base3_12715_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_12715_chunk3 : Leaf.unkPartM base3_12715_leaf base3_12715_leafM (List.take 32 (List.drop 96 base3_12715_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_12715_chunk4 : Leaf.unkPartM base3_12715_leaf base3_12715_leafM (List.take 32 (List.drop 128 base3_12715_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_12715_rest : Leaf.restPart base3_12715 base3_12715_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_12715_checked : Leaf.check base3_12715 [] base3_12715_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_12715) (ok := base3_12715_leaf) (chunks := [(List.take 32 base3_12715_U), (List.take 32 (List.drop 32 base3_12715_U)), (List.take 32 (List.drop 64 base3_12715_U)), (List.take 32 (List.drop 96 base3_12715_U)), (List.take 32 (List.drop 128 base3_12715_U))]) base3_12715_ok rfl ?_ base3_12715_leafM_ok ?_ base3_12715_rest
  · rw [base3_12715_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12715_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12715_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12715_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12715_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_12715_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 12716. A private group that is empty is not listed. -/
def base3_12716 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 4}, {2, 3}, {2, 5}, {4, 5}, {0, 2, 3}, {1, 3, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_12716_nz : NeZero base3_12716.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_12716_U : List (Fin base3_12716.n × Fin base3_12716.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base3_12716_unknowns : base3_12716.unknownList = base3_12716_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_12716_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 3), 1), (.pos (.cap 5), 1),
    (.pos (.floor {0, 2} [0, 1, 3, 7]), 1), (.pos (.floor {1, 4} [0, 2, 5, 8]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 9]), 1),
    (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 10, 11]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.nosilent 0 8 2 5), 1), (.pos (.sees 0 3 [4, 9, 12, 13]), 1),
    (.pos (.sees 0 5 [6, 10, 11, 13]), 1), (.pos (.sees 3 1 [2, 8, 13]), 1), (.pos (.sees 5 0 [1, 7, 12]), 1),
    (.pos (.sees 13 4 [5, 8, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_12716_leafM : List (List ℕ) :=
  [[], [], [], [139], [293], [569], [3177], [], [], [], [], [12816], [11328], [8452], [4226], [2336]]

/-- The masks are those of the entries. -/
theorem base3_12716_leafM_ok : base3_12716_leafM = base3_12716_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_12716_plainE : base3_12716.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_12716_inj : Function.Injective base3_12716.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_12716_ok : Leaf.okPart base3_12716 [] base3_12716_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_12716_chunk0 : Leaf.unkPartM base3_12716_leaf base3_12716_leafM (List.take 32 base3_12716_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_12716_chunk1 : Leaf.unkPartM base3_12716_leaf base3_12716_leafM (List.take 32 (List.drop 32 base3_12716_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_12716_chunk2 : Leaf.unkPartM base3_12716_leaf base3_12716_leafM (List.take 32 (List.drop 64 base3_12716_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_12716_chunk3 : Leaf.unkPartM base3_12716_leaf base3_12716_leafM (List.take 32 (List.drop 96 base3_12716_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_12716_rest : Leaf.restPart base3_12716 base3_12716_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_12716_checked : Leaf.check base3_12716 [] base3_12716_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_12716) (ok := base3_12716_leaf) (chunks := [(List.take 32 base3_12716_U), (List.take 32 (List.drop 32 base3_12716_U)), (List.take 32 (List.drop 64 base3_12716_U)), (List.take 32 (List.drop 96 base3_12716_U))]) base3_12716_ok rfl ?_ base3_12716_leafM_ok ?_ base3_12716_rest
  · rw [base3_12716_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12716_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12716_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12716_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_12716_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 12717. A private group that is empty is not listed. -/
def base3_12717 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 4}, {2, 3}, {3, 5}, {4, 5}, {0, 2, 3}, {1, 3, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_12717_nz : NeZero base3_12717.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_12717_U : List (Fin base3_12717.n × Fin base3_12717.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base3_12717_unknowns : base3_12717.unknownList = base3_12717_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_12717_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.nosilent 0 8 2 5), 1),
    (.pos (.sees 0 2 [3, 7, 9, 12]), 1), (.pos (.sees 0 5 [6, 10, 11, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_12717_leafM : List (List ℕ) :=
  [[], [17], [33], [], [], [], [4744], [11328]]

/-- The masks are those of the entries. -/
theorem base3_12717_leafM_ok : base3_12717_leafM = base3_12717_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_12717_plainE : base3_12717.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_12717_inj : Function.Injective base3_12717.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_12717_ok : Leaf.okPart base3_12717 [] base3_12717_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_12717_chunk0 : Leaf.unkPartM base3_12717_leaf base3_12717_leafM (List.take 32 base3_12717_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_12717_chunk1 : Leaf.unkPartM base3_12717_leaf base3_12717_leafM (List.take 32 (List.drop 32 base3_12717_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_12717_chunk2 : Leaf.unkPartM base3_12717_leaf base3_12717_leafM (List.take 32 (List.drop 64 base3_12717_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_12717_chunk3 : Leaf.unkPartM base3_12717_leaf base3_12717_leafM (List.take 32 (List.drop 96 base3_12717_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_12717_rest : Leaf.restPart base3_12717 base3_12717_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_12717_checked : Leaf.check base3_12717 [] base3_12717_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_12717) (ok := base3_12717_leaf) (chunks := [(List.take 32 base3_12717_U), (List.take 32 (List.drop 32 base3_12717_U)), (List.take 32 (List.drop 64 base3_12717_U)), (List.take 32 (List.drop 96 base3_12717_U))]) base3_12717_ok rfl ?_ base3_12717_leafM_ok ?_ base3_12717_rest
  · rw [base3_12717_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12717_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12717_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12717_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_12717_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 12718. A private group that is empty is not listed. -/
def base3_12718 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 4}, {2, 3}, {4, 5}, {0, 2, 3}, {1, 3, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 3, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_12718_nz : NeZero base3_12718.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_12718_U : List (Fin base3_12718.n × Fin base3_12718.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (6 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (7 : Fin 13))]

theorem base3_12718_unknowns : base3_12718.unknownList = base3_12718_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_12718_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 5 6), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.floor {4, 5} [0, 5, 6, 10]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.nosilent 0 8 2 5), 1), (.pos (.sees 0 3 [4, 9, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_12718_leafM : List (List ℕ) :=
  [[], [], [9], [1121], [], [], [], [], [6672]]

/-- The masks are those of the entries. -/
theorem base3_12718_leafM_ok : base3_12718_leafM = base3_12718_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_12718_plainE : base3_12718.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_12718_inj : Function.Injective base3_12718.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_12718_ok : Leaf.okPart base3_12718 [] base3_12718_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_12718_chunk0 : Leaf.unkPartM base3_12718_leaf base3_12718_leafM (List.take 32 base3_12718_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_12718_chunk1 : Leaf.unkPartM base3_12718_leaf base3_12718_leafM (List.take 32 (List.drop 32 base3_12718_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_12718_chunk2 : Leaf.unkPartM base3_12718_leaf base3_12718_leafM (List.take 32 (List.drop 64 base3_12718_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_12718_chunk3 : Leaf.unkPartM base3_12718_leaf base3_12718_leafM (List.take 32 (List.drop 96 base3_12718_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_12718_rest : Leaf.restPart base3_12718 base3_12718_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_12718_checked : Leaf.check base3_12718 [] base3_12718_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_12718) (ok := base3_12718_leaf) (chunks := [(List.take 32 base3_12718_U), (List.take 32 (List.drop 32 base3_12718_U)), (List.take 32 (List.drop 64 base3_12718_U)), (List.take 32 (List.drop 96 base3_12718_U))]) base3_12718_ok rfl ?_ base3_12718_leafM_ok ?_ base3_12718_rest
  · rw [base3_12718_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12718_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12718_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12718_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_12718_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 12719. A private group that is empty is not listed. -/
def base3_12719 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 4}, {2, 4}, {2, 5}, {3, 5}, {4, 5}, {0, 2, 3}, {1, 3, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_12719_nz : NeZero base3_12719.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_12719_U : List (Fin base3_12719.n × Fin base3_12719.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (8 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (14 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (8 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (1 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (7 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (13 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (6 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (12 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (5 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (9 : Fin 15))]

theorem base3_12719_unknowns : base3_12719.unknownList = base3_12719_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_12719_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 3), 1), (.pos (.cap 5), 2),
    (.pos (.paircap 6 9), 1), (.pos (.floor {0, 2} [0, 1, 3, 7]), 1), (.pos (.floor {1, 4} [0, 2, 5, 8]), 2),
    (.pos (.floor {2, 3} [0, 3, 4]), 1), (.pos (.floor {2, 4} [0, 3, 5, 9]), 2), (.pos (.floor {3, 4} [0, 4, 5]), 1),
    (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 9, 10, 12]), 1), (.pos (.contact 0 1), 3), (.pos (.contact 0 2), 2),
    (.pos (.contact 0 4), 1), (.pos (.nosilent 0 7 1 3), 3), (.pos (.pair 1 5 (none : Option (Fin 15))), 1),
    (.pos (.nosilent 0 8 2 5), 2), (.pos (.sees 0 3 [4, 11, 13, 14]), 1), (.pos (.sees 0 5 [6, 10, 11, 12, 14]), 3),
    (.pos (.sees 3 1 [2, 8, 14]), 1), (.pos (.sees 5 0 [1, 7, 13]), 1), (.pos (.sees 5 3 [4, 11, 13, 14]), 1),
    (.pos (.sees 5 5 [6, 10, 11, 12, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_12719_leafM : List (List ℕ) :=
  [[], [], [], [], [139], [293], [25], [553], [49], [5737], [], [], [], [], [], [], [26640], [23616], [16644], [8322], [26640], [23616]]

/-- The masks are those of the entries. -/
theorem base3_12719_leafM_ok : base3_12719_leafM = base3_12719_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_12719_plainE : base3_12719.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_12719_inj : Function.Injective base3_12719.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_12719_ok : Leaf.okPart base3_12719 [] base3_12719_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_12719_chunk0 : Leaf.unkPartM base3_12719_leaf base3_12719_leafM (List.take 32 base3_12719_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_12719_chunk1 : Leaf.unkPartM base3_12719_leaf base3_12719_leafM (List.take 32 (List.drop 32 base3_12719_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_12719_chunk2 : Leaf.unkPartM base3_12719_leaf base3_12719_leafM (List.take 32 (List.drop 64 base3_12719_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_12719_chunk3 : Leaf.unkPartM base3_12719_leaf base3_12719_leafM (List.take 32 (List.drop 96 base3_12719_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_12719_chunk4 : Leaf.unkPartM base3_12719_leaf base3_12719_leafM (List.take 32 (List.drop 128 base3_12719_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_12719_rest : Leaf.restPart base3_12719 base3_12719_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_12719_checked : Leaf.check base3_12719 [] base3_12719_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_12719) (ok := base3_12719_leaf) (chunks := [(List.take 32 base3_12719_U), (List.take 32 (List.drop 32 base3_12719_U)), (List.take 32 (List.drop 64 base3_12719_U)), (List.take 32 (List.drop 96 base3_12719_U)), (List.take 32 (List.drop 128 base3_12719_U))]) base3_12719_ok rfl ?_ base3_12719_leafM_ok ?_ base3_12719_rest
  · rw [base3_12719_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12719_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12719_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12719_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_12719_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_12719_chunk4

end Erdos151
