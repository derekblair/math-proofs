import MathProofs.Erdos151.RamseyClassFast

/-! Representatives 11700 to 11719 of the count triple (7, 19, 37) at 131 edges.
Every representative is a configuration with one leaf whose certificate the kernel
checks in parts: the entries, the unknowns in chunks (by the values of their positions and
the bit masks of their lists), and the remaining conditions. The unknowns are listed once;
the chunks are cuts of that list. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11700. A private group that is empty is not listed. -/
def base3_11700 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {2, 4}, {3, 5}, {4, 5}, {1, 3, 4}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11700_nz : NeZero base3_11700.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11700_U : List (Fin base3_11700.n × Fin base3_11700.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base3_11700_unknowns : base3_11700.unknownList = base3_11700_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11700_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {0} [0, 1]), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 8]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 1),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1), (.pos (.contact 0 5), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 1 3), 1), (.pos (.sees 0 5 [6, 10, 11, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11700_leafM : List (List ℕ) :=
  [[], [3], [17], [], [], [], [], [], [], [], [], [11328]]

/-- The masks are those of the entries. -/
theorem base3_11700_leafM_ok : base3_11700_leafM = base3_11700_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11700_plainE : base3_11700.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11700_inj : Function.Injective base3_11700.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11700_ok : Leaf.okPart base3_11700 [] base3_11700_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11700_chunk0 : Leaf.unkPartM base3_11700_leaf base3_11700_leafM (List.take 32 base3_11700_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11700_chunk1 : Leaf.unkPartM base3_11700_leaf base3_11700_leafM (List.take 32 (List.drop 32 base3_11700_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11700_chunk2 : Leaf.unkPartM base3_11700_leaf base3_11700_leafM (List.take 32 (List.drop 64 base3_11700_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11700_chunk3 : Leaf.unkPartM base3_11700_leaf base3_11700_leafM (List.take 32 (List.drop 96 base3_11700_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11700_rest : Leaf.restPart base3_11700 base3_11700_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11700_checked : Leaf.check base3_11700 [] base3_11700_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11700) (ok := base3_11700_leaf) (chunks := [(List.take 32 base3_11700_U), (List.take 32 (List.drop 32 base3_11700_U)), (List.take 32 (List.drop 64 base3_11700_U)), (List.take 32 (List.drop 96 base3_11700_U))]) base3_11700_ok rfl ?_ base3_11700_leafM_ok ?_ base3_11700_rest
  · rw [base3_11700_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11700_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11700_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11700_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11700_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11701. A private group that is empty is not listed. -/
def base3_11701 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {2, 5}, {3, 4}, {4, 5}, {1, 3, 4}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 2, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11701_nz : NeZero base3_11701.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11701_U : List (Fin base3_11701.n × Fin base3_11701.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base3_11701_unknowns : base3_11701.unknownList = base3_11701_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11701_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 6), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1),
    (.pos (.impossibleFloor {0, 2} [0, 1, 3, 8]), 1), (.pos (.floor {2, 5} [0, 3, 6, 9]), 1), (.pos (.floor {3, 5} [0, 4, 6]), 1),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 1 3), 1), (.pos (.pair 2 6 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 4 [5, 10, 11, 12, 13]), 1), (.pos (.sees 6 0 [1, 7, 8]), 1), (.pos (.sees 6 4 [5, 10, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11701_leafM : List (List ℕ) :=
  [[], [], [], [], [585], [81], [], [], [], [], [], [], [15392], [386], [15392]]

/-- The masks are those of the entries. -/
theorem base3_11701_leafM_ok : base3_11701_leafM = base3_11701_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11701_plainE : base3_11701.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11701_inj : Function.Injective base3_11701.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11701_ok : Leaf.okPart base3_11701 [] base3_11701_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11701_chunk0 : Leaf.unkPartM base3_11701_leaf base3_11701_leafM (List.take 32 base3_11701_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11701_chunk1 : Leaf.unkPartM base3_11701_leaf base3_11701_leafM (List.take 32 (List.drop 32 base3_11701_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11701_chunk2 : Leaf.unkPartM base3_11701_leaf base3_11701_leafM (List.take 32 (List.drop 64 base3_11701_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11701_chunk3 : Leaf.unkPartM base3_11701_leaf base3_11701_leafM (List.take 32 (List.drop 96 base3_11701_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_11701_chunk4 : Leaf.unkPartM base3_11701_leaf base3_11701_leafM (List.take 32 (List.drop 128 base3_11701_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11701_rest : Leaf.restPart base3_11701 base3_11701_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11701_checked : Leaf.check base3_11701 [] base3_11701_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11701) (ok := base3_11701_leaf) (chunks := [(List.take 32 base3_11701_U), (List.take 32 (List.drop 32 base3_11701_U)), (List.take 32 (List.drop 64 base3_11701_U)), (List.take 32 (List.drop 96 base3_11701_U)), (List.take 32 (List.drop 128 base3_11701_U))]) base3_11701_ok rfl ?_ base3_11701_leafM_ok ?_ base3_11701_rest
  · rw [base3_11701_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11701_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11701_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11701_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11701_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11701_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11702. A private group that is empty is not listed. -/
def base3_11702 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {1, 3, 4}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11702_nz : NeZero base3_11702.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11702_U : List (Fin base3_11702.n × Fin base3_11702.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (6 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15))]

theorem base3_11702_unknowns : base3_11702.unknownList = base3_11702_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11702_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 6), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 8]), 2), (.pos (.floor {1, 5} [0, 2, 6]), 1),
    (.pos (.floor {2, 5} [0, 3, 6, 9]), 1), (.pos (.floor {3, 5} [0, 4, 6, 11]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 2),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 7 1 2), 2), (.pos (.nosilent 0 8 1 3), 2), (.pos (.sees 0 4 [5, 10, 12, 13, 14]), 2),
    (.pos (.sees 6 0 [1, 7, 8]), 1), (.pos (.sees 6 4 [5, 10, 12, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11702_leafM : List (List ℕ) :=
  [[], [], [17], [], [], [69], [585], [2129], [], [], [], [], [], [], [29728], [386], [29728]]

/-- The masks are those of the entries. -/
theorem base3_11702_leafM_ok : base3_11702_leafM = base3_11702_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11702_plainE : base3_11702.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11702_inj : Function.Injective base3_11702.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11702_ok : Leaf.okPart base3_11702 [] base3_11702_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11702_chunk0 : Leaf.unkPartM base3_11702_leaf base3_11702_leafM (List.take 32 base3_11702_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11702_chunk1 : Leaf.unkPartM base3_11702_leaf base3_11702_leafM (List.take 32 (List.drop 32 base3_11702_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11702_chunk2 : Leaf.unkPartM base3_11702_leaf base3_11702_leafM (List.take 32 (List.drop 64 base3_11702_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11702_chunk3 : Leaf.unkPartM base3_11702_leaf base3_11702_leafM (List.take 32 (List.drop 96 base3_11702_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_11702_chunk4 : Leaf.unkPartM base3_11702_leaf base3_11702_leafM (List.take 32 (List.drop 128 base3_11702_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11702_rest : Leaf.restPart base3_11702 base3_11702_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11702_checked : Leaf.check base3_11702 [] base3_11702_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11702) (ok := base3_11702_leaf) (chunks := [(List.take 32 base3_11702_U), (List.take 32 (List.drop 32 base3_11702_U)), (List.take 32 (List.drop 64 base3_11702_U)), (List.take 32 (List.drop 96 base3_11702_U)), (List.take 32 (List.drop 128 base3_11702_U))]) base3_11702_ok rfl ?_ base3_11702_leafM_ok ?_ base3_11702_rest
  · rw [base3_11702_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11702_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11702_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11702_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11702_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11702_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11703. A private group that is empty is not listed. -/
def base3_11703 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {2, 5}, {3, 4}, {4, 5}, {1, 3, 4}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11703_nz : NeZero base3_11703.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11703_U : List (Fin base3_11703.n × Fin base3_11703.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base3_11703_unknowns : base3_11703.unknownList = base3_11703_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11703_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {2} [0, 3]), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 8]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 6), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 1 3), 1), (.pos (.sees 0 4 [5, 10, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11703_leafM : List (List ℕ) :=
  [[], [9], [17], [], [], [], [], [], [], [], [], [15392]]

/-- The masks are those of the entries. -/
theorem base3_11703_leafM_ok : base3_11703_leafM = base3_11703_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11703_plainE : base3_11703.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11703_inj : Function.Injective base3_11703.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11703_ok : Leaf.okPart base3_11703 [] base3_11703_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11703_chunk0 : Leaf.unkPartM base3_11703_leaf base3_11703_leafM (List.take 32 base3_11703_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11703_chunk1 : Leaf.unkPartM base3_11703_leaf base3_11703_leafM (List.take 32 (List.drop 32 base3_11703_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11703_chunk2 : Leaf.unkPartM base3_11703_leaf base3_11703_leafM (List.take 32 (List.drop 64 base3_11703_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11703_chunk3 : Leaf.unkPartM base3_11703_leaf base3_11703_leafM (List.take 32 (List.drop 96 base3_11703_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_11703_chunk4 : Leaf.unkPartM base3_11703_leaf base3_11703_leafM (List.take 32 (List.drop 128 base3_11703_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11703_rest : Leaf.restPart base3_11703 base3_11703_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11703_checked : Leaf.check base3_11703 [] base3_11703_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11703) (ok := base3_11703_leaf) (chunks := [(List.take 32 base3_11703_U), (List.take 32 (List.drop 32 base3_11703_U)), (List.take 32 (List.drop 64 base3_11703_U)), (List.take 32 (List.drop 96 base3_11703_U)), (List.take 32 (List.drop 128 base3_11703_U))]) base3_11703_ok rfl ?_ base3_11703_leafM_ok ?_ base3_11703_rest
  · rw [base3_11703_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11703_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11703_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11703_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11703_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11703_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11704. A private group that is empty is not listed. -/
def base3_11704 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {2, 5}, {3, 5}, {4, 5}, {1, 3, 4}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11704_nz : NeZero base3_11704.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11704_U : List (Fin base3_11704.n × Fin base3_11704.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base3_11704_unknowns : base3_11704.unknownList = base3_11704_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11704_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 6), 1), (.pos (.paircap 9 12), 1),
    (.pos (.floor (∅ : Finset (Fin 6)) [0]), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 8]), 2),
    (.pos (.floor {2, 5} [0, 3, 6, 9]), 1), (.pos (.floor {3, 5} [0, 4, 6, 10]), 1), (.pos (.floor {4, 5} [0, 5, 6, 11]), 1),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 2), (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 2),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 2), 2), (.pos (.nosilent 0 8 1 3), 2),
    (.pos (.pair 2 6 (none : Option (Fin 14))), 1), (.pos (.sees 0 3 [4, 10, 12, 13]), 1), (.pos (.sees 0 4 [5, 11, 12, 13]), 1),
    (.pos (.sees 6 0 [1, 7, 8]), 1), (.pos (.sees 12 5 [6, 9, 10, 11, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11704_leafM : List (List ℕ) :=
  [[], [], [], [1], [], [], [585], [1105], [2145], [], [], [], [], [], [], [], [13328], [14368], [386], [11840]]

/-- The masks are those of the entries. -/
theorem base3_11704_leafM_ok : base3_11704_leafM = base3_11704_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11704_plainE : base3_11704.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11704_inj : Function.Injective base3_11704.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11704_ok : Leaf.okPart base3_11704 [] base3_11704_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11704_chunk0 : Leaf.unkPartM base3_11704_leaf base3_11704_leafM (List.take 32 base3_11704_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11704_chunk1 : Leaf.unkPartM base3_11704_leaf base3_11704_leafM (List.take 32 (List.drop 32 base3_11704_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11704_chunk2 : Leaf.unkPartM base3_11704_leaf base3_11704_leafM (List.take 32 (List.drop 64 base3_11704_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11704_chunk3 : Leaf.unkPartM base3_11704_leaf base3_11704_leafM (List.take 32 (List.drop 96 base3_11704_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11704_rest : Leaf.restPart base3_11704 base3_11704_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11704_checked : Leaf.check base3_11704 [] base3_11704_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11704) (ok := base3_11704_leaf) (chunks := [(List.take 32 base3_11704_U), (List.take 32 (List.drop 32 base3_11704_U)), (List.take 32 (List.drop 64 base3_11704_U)), (List.take 32 (List.drop 96 base3_11704_U))]) base3_11704_ok rfl ?_ base3_11704_leafM_ok ?_ base3_11704_rest
  · rw [base3_11704_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11704_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11704_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11704_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11704_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11705. A private group that is empty is not listed. -/
def base3_11705 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {1, 4}, {2, 5}, {4, 5}, {0, 3, 4}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 2, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11705_nz : NeZero base3_11705.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11705_U : List (Fin base3_11705.n × Fin base3_11705.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base3_11705_unknowns : base3_11705.unknownList = base3_11705_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11705_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 3 6), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.floor {2, 5} [0, 3, 6, 10]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 1 4), 1),
    (.pos (.sees 0 4 [5, 9, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11705_leafM : List (List ℕ) :=
  [[], [], [17], [], [1097], [], [], [], [], [14880]]

/-- The masks are those of the entries. -/
theorem base3_11705_leafM_ok : base3_11705_leafM = base3_11705_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11705_plainE : base3_11705.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11705_inj : Function.Injective base3_11705.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11705_ok : Leaf.okPart base3_11705 [] base3_11705_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11705_chunk0 : Leaf.unkPartM base3_11705_leaf base3_11705_leafM (List.take 32 base3_11705_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11705_chunk1 : Leaf.unkPartM base3_11705_leaf base3_11705_leafM (List.take 32 (List.drop 32 base3_11705_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11705_chunk2 : Leaf.unkPartM base3_11705_leaf base3_11705_leafM (List.take 32 (List.drop 64 base3_11705_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11705_chunk3 : Leaf.unkPartM base3_11705_leaf base3_11705_leafM (List.take 32 (List.drop 96 base3_11705_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11705_rest : Leaf.restPart base3_11705 base3_11705_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11705_checked : Leaf.check base3_11705 [] base3_11705_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11705) (ok := base3_11705_leaf) (chunks := [(List.take 32 base3_11705_U), (List.take 32 (List.drop 32 base3_11705_U)), (List.take 32 (List.drop 64 base3_11705_U)), (List.take 32 (List.drop 96 base3_11705_U))]) base3_11705_ok rfl ?_ base3_11705_leafM_ok ?_ base3_11705_rest
  · rw [base3_11705_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11705_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11705_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11705_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11705_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11706. A private group that is empty is not listed. -/
def base3_11706 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {1, 5}, {2, 4}, {2, 5}, {4, 5}, {0, 3, 4}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11706_nz : NeZero base3_11706.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11706_U : List (Fin base3_11706.n × Fin base3_11706.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (13 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (6 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (11 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (7 : Fin 15))]

theorem base3_11706_unknowns : base3_11706.unknownList = base3_11706_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11706_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.paircap 8 9), 1), (.pos (.floor {3} [0, 4]), 2), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 3),
    (.pos (.floor {1, 3} [0, 2, 4]), 1), (.pos (.floor {2, 4} [0, 3, 5, 10]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1),
    (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 9, 11]), 1), (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1), (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 2),
    (.pos (.nosilent 0 8 1 4), 3), (.pos (.sees 0 4 [5, 10, 12, 13, 14]), 1), (.pos (.sees 0 5 [6, 9, 11, 12, 14]), 2),
    (.pos (.sees 2 4 [5, 10, 12, 13, 14]), 1), (.pos (.sees 3 3 [4, 8, 13, 14]), 1), (.pos (.sees 8 1 [2, 7, 9]), 1),
    (.pos (.sees 12 2 [3, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11706_leafM : List (List ℕ) :=
  [[], [], [], [], [17], [], [21], [1065], [143], [2637], [], [], [], [], [], [], [29728], [23104], [29728], [24848], [644], [3080]]

/-- The masks are those of the entries. -/
theorem base3_11706_leafM_ok : base3_11706_leafM = base3_11706_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11706_plainE : base3_11706.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11706_inj : Function.Injective base3_11706.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11706_ok : Leaf.okPart base3_11706 [] base3_11706_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11706_chunk0 : Leaf.unkPartM base3_11706_leaf base3_11706_leafM (List.take 32 base3_11706_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11706_chunk1 : Leaf.unkPartM base3_11706_leaf base3_11706_leafM (List.take 32 (List.drop 32 base3_11706_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11706_chunk2 : Leaf.unkPartM base3_11706_leaf base3_11706_leafM (List.take 32 (List.drop 64 base3_11706_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11706_chunk3 : Leaf.unkPartM base3_11706_leaf base3_11706_leafM (List.take 32 (List.drop 96 base3_11706_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_11706_chunk4 : Leaf.unkPartM base3_11706_leaf base3_11706_leafM (List.take 32 (List.drop 128 base3_11706_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11706_rest : Leaf.restPart base3_11706 base3_11706_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11706_checked : Leaf.check base3_11706 [] base3_11706_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11706) (ok := base3_11706_leaf) (chunks := [(List.take 32 base3_11706_U), (List.take 32 (List.drop 32 base3_11706_U)), (List.take 32 (List.drop 64 base3_11706_U)), (List.take 32 (List.drop 96 base3_11706_U)), (List.take 32 (List.drop 128 base3_11706_U))]) base3_11706_ok rfl ?_ base3_11706_leafM_ok ?_ base3_11706_rest
  · rw [base3_11706_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11706_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11706_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11706_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11706_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11706_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11707. A private group that is empty is not listed. -/
def base3_11707 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {0, 4}, {2, 5}, {4, 5}, {1, 3, 4}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 2, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11707_nz : NeZero base3_11707.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11707_U : List (Fin base3_11707.n × Fin base3_11707.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base3_11707_unknowns : base3_11707.unknownList = base3_11707_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11707_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 3), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {0, 4} [0, 1, 5, 9]), 1), (.pos (.floor {2, 5} [0, 3, 6, 10]), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 8]), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 4), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 1 4), 1),
    (.pos (.sees 0 4 [5, 9, 11, 12, 13]), 1), (.pos (.sees 0 5 [6, 10, 11, 13]), 1), (.pos (.sees 1 5 [6, 10, 11, 13]), 1),
    (.pos (.sees 3 4 [5, 9, 11, 12, 13]), 1), (.pos (.sees 12 0 [1, 7, 8, 9]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11707_leafM : List (List ℕ) :=
  [[], [], [], [], [547], [1097], [143], [283], [], [], [], [], [14880], [11328], [11328], [14880], [898]]

/-- The masks are those of the entries. -/
theorem base3_11707_leafM_ok : base3_11707_leafM = base3_11707_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11707_plainE : base3_11707.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11707_inj : Function.Injective base3_11707.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11707_ok : Leaf.okPart base3_11707 [] base3_11707_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11707_chunk0 : Leaf.unkPartM base3_11707_leaf base3_11707_leafM (List.take 32 base3_11707_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11707_chunk1 : Leaf.unkPartM base3_11707_leaf base3_11707_leafM (List.take 32 (List.drop 32 base3_11707_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11707_chunk2 : Leaf.unkPartM base3_11707_leaf base3_11707_leafM (List.take 32 (List.drop 64 base3_11707_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11707_chunk3 : Leaf.unkPartM base3_11707_leaf base3_11707_leafM (List.take 32 (List.drop 96 base3_11707_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11707_rest : Leaf.restPart base3_11707 base3_11707_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11707_checked : Leaf.check base3_11707 [] base3_11707_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11707) (ok := base3_11707_leaf) (chunks := [(List.take 32 base3_11707_U), (List.take 32 (List.drop 32 base3_11707_U)), (List.take 32 (List.drop 64 base3_11707_U)), (List.take 32 (List.drop 96 base3_11707_U))]) base3_11707_ok rfl ?_ base3_11707_leafM_ok ?_ base3_11707_rest
  · rw [base3_11707_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11707_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11707_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11707_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11707_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11708. A private group that is empty is not listed. -/
def base3_11708 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {0, 4}, {2, 4}, {2, 5}, {4, 5}, {1, 3, 5}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11708_nz : NeZero base3_11708.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11708_U : List (Fin base3_11708.n × Fin base3_11708.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (7 : Fin 15))]

theorem base3_11708_unknowns : base3_11708.unknownList = base3_11708_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11708_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 3), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {0, 3} [0, 1, 4, 8]), 1), (.pos (.floor {2, 5} [0, 3, 6, 11]), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 9, 10]), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 4), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 1 4), 1),
    (.pos (.sees 0 4 [5, 9, 10, 12, 14]), 1), (.pos (.sees 0 5 [6, 11, 12, 13, 14]), 1), (.pos (.sees 1 5 [6, 11, 12, 13, 14]), 1),
    (.pos (.sees 3 3 [4, 8, 13, 14]), 1), (.pos (.sees 12 2 [3, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11708_leafM : List (List ℕ) :=
  [[], [], [], [], [275], [2121], [143], [1579], [], [], [], [], [22048], [30784], [30784], [24848], [3080]]

/-- The masks are those of the entries. -/
theorem base3_11708_leafM_ok : base3_11708_leafM = base3_11708_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11708_plainE : base3_11708.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11708_inj : Function.Injective base3_11708.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11708_ok : Leaf.okPart base3_11708 [] base3_11708_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11708_chunk0 : Leaf.unkPartM base3_11708_leaf base3_11708_leafM (List.take 32 base3_11708_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11708_chunk1 : Leaf.unkPartM base3_11708_leaf base3_11708_leafM (List.take 32 (List.drop 32 base3_11708_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11708_chunk2 : Leaf.unkPartM base3_11708_leaf base3_11708_leafM (List.take 32 (List.drop 64 base3_11708_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11708_chunk3 : Leaf.unkPartM base3_11708_leaf base3_11708_leafM (List.take 32 (List.drop 96 base3_11708_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_11708_chunk4 : Leaf.unkPartM base3_11708_leaf base3_11708_leafM (List.take 32 (List.drop 128 base3_11708_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11708_rest : Leaf.restPart base3_11708 base3_11708_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11708_checked : Leaf.check base3_11708 [] base3_11708_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11708) (ok := base3_11708_leaf) (chunks := [(List.take 32 base3_11708_U), (List.take 32 (List.drop 32 base3_11708_U)), (List.take 32 (List.drop 64 base3_11708_U)), (List.take 32 (List.drop 96 base3_11708_U)), (List.take 32 (List.drop 128 base3_11708_U))]) base3_11708_ok rfl ?_ base3_11708_leafM_ok ?_ base3_11708_rest
  · rw [base3_11708_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11708_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11708_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11708_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11708_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11708_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11709. A private group that is empty is not listed. -/
def base3_11709 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {0, 4}, {1, 4}, {2, 5}, {4, 5}, {2, 3, 5}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11709_nz : NeZero base3_11709.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11709_U : List (Fin base3_11709.n × Fin base3_11709.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (7 : Fin 15))]

theorem base3_11709_unknowns : base3_11709.unknownList = base3_11709_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11709_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 7), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 8]), 1),
    (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 9, 10]), 1), (.pos (.contact 0 3), 1), (.pos (.pair 1 3 (none : Option (Fin 15))), 1),
    (.pos (.pair 2 3 (none : Option (Fin 15))), 1), (.pos (.sees 0 5 [6, 11, 12, 13, 14]), 1), (.pos (.sees 1 5 [6, 11, 12, 13, 14]), 1),
    (.pos (.sees 2 5 [6, 11, 12, 13, 14]), 1), (.pos (.sees 7 5 [6, 11, 12, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11709_leafM : List (List ℕ) :=
  [[], [], [], [], [], [407], [1703], [], [], [], [30784], [30784], [30784], [30784]]

/-- The masks are those of the entries. -/
theorem base3_11709_leafM_ok : base3_11709_leafM = base3_11709_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11709_plainE : base3_11709.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11709_inj : Function.Injective base3_11709.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11709_ok : Leaf.okPart base3_11709 [] base3_11709_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11709_chunk0 : Leaf.unkPartM base3_11709_leaf base3_11709_leafM (List.take 32 base3_11709_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11709_chunk1 : Leaf.unkPartM base3_11709_leaf base3_11709_leafM (List.take 32 (List.drop 32 base3_11709_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11709_chunk2 : Leaf.unkPartM base3_11709_leaf base3_11709_leafM (List.take 32 (List.drop 64 base3_11709_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11709_chunk3 : Leaf.unkPartM base3_11709_leaf base3_11709_leafM (List.take 32 (List.drop 96 base3_11709_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_11709_chunk4 : Leaf.unkPartM base3_11709_leaf base3_11709_leafM (List.take 32 (List.drop 128 base3_11709_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11709_rest : Leaf.restPart base3_11709 base3_11709_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11709_checked : Leaf.check base3_11709 [] base3_11709_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11709) (ok := base3_11709_leaf) (chunks := [(List.take 32 base3_11709_U), (List.take 32 (List.drop 32 base3_11709_U)), (List.take 32 (List.drop 64 base3_11709_U)), (List.take 32 (List.drop 96 base3_11709_U)), (List.take 32 (List.drop 128 base3_11709_U))]) base3_11709_ok rfl ?_ base3_11709_leafM_ok ?_ base3_11709_rest
  · rw [base3_11709_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11709_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11709_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11709_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11709_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11709_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11710. A private group that is empty is not listed. -/
def base3_11710 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {0, 4}, {1, 5}, {2, 5}, {4, 5}, {2, 3, 4}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11710_nz : NeZero base3_11710.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11710_U : List (Fin base3_11710.n × Fin base3_11710.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (6 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (7 : Fin 15))]

theorem base3_11710_unknowns : base3_11710.unknownList = base3_11710_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11710_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 1), 3), (.pos (.cap 2), 1),
    (.pos (.cap 7), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 4),
    (.pos (.floor {0, 3} [0, 1, 4, 8]), 2), (.pos (.floor {0, 4} [0, 1, 5, 9]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1),
    (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 8]), 1), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 9]), 1), (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7, 10]), 1),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 3), (.pos (.contact 0 6), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.pair 1 3 (none : Option (Fin 15))), 1), (.pos (.nosilent 0 8 1 4), 1),
    (.pos (.sees 0 4 [5, 9, 12, 13, 14]), 2), (.pos (.sees 0 5 [6, 10, 11, 12, 14]), 2), (.pos (.sees 1 2 [3, 11, 13]), 1),
    (.pos (.sees 1 4 [5, 9, 12, 13, 14]), 1), (.pos (.sees 1 5 [6, 10, 11, 12, 14]), 2), (.pos (.sees 11 1 [2, 7, 10]), 1),
    (.pos (.sees 12 1 [2, 7, 10]), 1), (.pos (.sees 13 0 [1, 7, 8, 9]), 1), (.pos (.sees 14 1 [2, 7, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11710_leafM : List (List ℕ) :=
  [[], [], [], [], [17], [], [275], [547], [143], [407], [679], [1223], [], [], [], [], [], [], [29216], [23616], [10248], [29216], [23616], [1156], [1156], [898], [1156]]

/-- The masks are those of the entries. -/
theorem base3_11710_leafM_ok : base3_11710_leafM = base3_11710_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11710_plainE : base3_11710.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11710_inj : Function.Injective base3_11710.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11710_ok : Leaf.okPart base3_11710 [] base3_11710_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11710_chunk0 : Leaf.unkPartM base3_11710_leaf base3_11710_leafM (List.take 32 base3_11710_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11710_chunk1 : Leaf.unkPartM base3_11710_leaf base3_11710_leafM (List.take 32 (List.drop 32 base3_11710_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11710_chunk2 : Leaf.unkPartM base3_11710_leaf base3_11710_leafM (List.take 32 (List.drop 64 base3_11710_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11710_chunk3 : Leaf.unkPartM base3_11710_leaf base3_11710_leafM (List.take 32 (List.drop 96 base3_11710_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_11710_chunk4 : Leaf.unkPartM base3_11710_leaf base3_11710_leafM (List.take 32 (List.drop 128 base3_11710_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11710_rest : Leaf.restPart base3_11710 base3_11710_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11710_checked : Leaf.check base3_11710 [] base3_11710_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11710) (ok := base3_11710_leaf) (chunks := [(List.take 32 base3_11710_U), (List.take 32 (List.drop 32 base3_11710_U)), (List.take 32 (List.drop 64 base3_11710_U)), (List.take 32 (List.drop 96 base3_11710_U)), (List.take 32 (List.drop 128 base3_11710_U))]) base3_11710_ok rfl ?_ base3_11710_leafM_ok ?_ base3_11710_rest
  · rw [base3_11710_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11710_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11710_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11710_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11710_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11710_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11711. A private group that is empty is not listed. -/
def base3_11711 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {0, 4}, {1, 5}, {2, 4}, {4, 5}, {2, 3, 5}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11711_nz : NeZero base3_11711.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11711_U : List (Fin base3_11711.n × Fin base3_11711.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (7 : Fin 15))]

theorem base3_11711_unknowns : base3_11711.unknownList = base3_11711_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11711_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 1), 3), (.pos (.cap 2), 1),
    (.pos (.cap 7), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 4),
    (.pos (.floor {0, 3} [0, 1, 4, 8]), 2), (.pos (.floor {0, 4} [0, 1, 5, 9]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1),
    (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 8]), 1), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 9]), 1), (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7, 10]), 1),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 3), (.pos (.contact 0 5), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.pair 1 3 (none : Option (Fin 15))), 1), (.pos (.nosilent 0 8 1 4), 1),
    (.pos (.sees 0 4 [5, 9, 11, 12, 14]), 1), (.pos (.sees 0 5 [6, 10, 12, 13, 14]), 3), (.pos (.sees 1 2 [3, 11, 13]), 1),
    (.pos (.sees 1 4 [5, 9, 11, 12, 14]), 1), (.pos (.sees 1 5 [6, 10, 12, 13, 14]), 2), (.pos (.sees 12 1 [2, 7, 10]), 1),
    (.pos (.sees 13 1 [2, 7, 10]), 1), (.pos (.sees 14 1 [2, 7, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11711_leafM : List (List ℕ) :=
  [[], [], [], [], [17], [], [275], [547], [143], [407], [679], [1223], [], [], [], [], [], [], [23072], [29760], [10248], [23072], [29760], [1156], [1156], [1156]]

/-- The masks are those of the entries. -/
theorem base3_11711_leafM_ok : base3_11711_leafM = base3_11711_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11711_plainE : base3_11711.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11711_inj : Function.Injective base3_11711.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11711_ok : Leaf.okPart base3_11711 [] base3_11711_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11711_chunk0 : Leaf.unkPartM base3_11711_leaf base3_11711_leafM (List.take 32 base3_11711_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11711_chunk1 : Leaf.unkPartM base3_11711_leaf base3_11711_leafM (List.take 32 (List.drop 32 base3_11711_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11711_chunk2 : Leaf.unkPartM base3_11711_leaf base3_11711_leafM (List.take 32 (List.drop 64 base3_11711_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11711_chunk3 : Leaf.unkPartM base3_11711_leaf base3_11711_leafM (List.take 32 (List.drop 96 base3_11711_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_11711_chunk4 : Leaf.unkPartM base3_11711_leaf base3_11711_leafM (List.take 32 (List.drop 128 base3_11711_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11711_rest : Leaf.restPart base3_11711 base3_11711_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11711_checked : Leaf.check base3_11711 [] base3_11711_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11711) (ok := base3_11711_leaf) (chunks := [(List.take 32 base3_11711_U), (List.take 32 (List.drop 32 base3_11711_U)), (List.take 32 (List.drop 64 base3_11711_U)), (List.take 32 (List.drop 96 base3_11711_U)), (List.take 32 (List.drop 128 base3_11711_U))]) base3_11711_ok rfl ?_ base3_11711_leafM_ok ?_ base3_11711_rest
  · rw [base3_11711_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11711_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11711_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11711_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11711_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11711_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11712. A private group that is empty is not listed. -/
def base3_11712 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {1, 3}, {2, 5}, {4, 5}, {2, 3, 4}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11712_nz : NeZero base3_11712.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11712_U : List (Fin base3_11712.n × Fin base3_11712.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base3_11712_unknowns : base3_11712.unknownList = base3_11712_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11712_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 8), (.pos (.cap 1), 2), (.pos (.cap 3), 2),
    (.pos (.cap 4), 3), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 8), (.pos (.floor {0, 2} [0, 1, 3]), 1),
    (.pos (.floor {0, 3} [0, 1, 4, 8]), 5), (.pos (.floor {1, 3} [0, 2, 4, 9]), 3), (.pos (.floor {2, 5} [0, 3, 6, 10]), 2),
    (.pos (.floor {3, 5} [0, 4, 6]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 2), (.pos (.impossibleFloor {0, 1, 3} [0, 1, 2, 4, 7, 8, 9]), 8),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 12]), 2), (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 3),
    (.pos (.contact 0 3), 3), (.pos (.contact 0 5), 3), (.pos (.nosilent 0 7 1 2), 6),
    (.pos (.nosilent 0 8 1 4), 3), (.pos (.pair 1 5 (none : Option (Fin 14))), 1), (.pos (.pair 1 6 (none : Option (Fin 14))), 1),
    (.pos (.nosilent 0 9 2 4), 5), (.pos (.sees 0 4 [5, 11, 12, 13]), 3), (.pos (.sees 0 5 [6, 10, 11, 13]), 5),
    (.pos (.sees 1 2 [3, 10, 12]), 1), (.pos (.sees 1 4 [5, 11, 12, 13]), 1), (.pos (.sees 1 5 [6, 10, 11, 13]), 1),
    (.pos (.sees 3 3 [4, 8, 9, 12, 13]), 2), (.pos (.sees 4 2 [3, 10, 12]), 1), (.pos (.sees 4 4 [5, 11, 12, 13]), 1),
    (.pos (.sees 4 5 [6, 10, 11, 13]), 2), (.pos (.sees 9 0 [1, 7, 8]), 2), (.pos (.sees 11 2 [3, 10, 12]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11712_leafM : List (List ℕ) :=
  [[], [], [], [], [], [11], [275], [533], [1097], [81], [143], [], [4153], [], [], [], [], [], [], [], [], [], [14368], [11328], [5128], [14368], [11328], [13072], [5128], [14368], [11328], [386], [5128]]

/-- The masks are those of the entries. -/
theorem base3_11712_leafM_ok : base3_11712_leafM = base3_11712_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11712_plainE : base3_11712.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11712_inj : Function.Injective base3_11712.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11712_ok : Leaf.okPart base3_11712 [] base3_11712_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11712_chunk0 : Leaf.unkPartM base3_11712_leaf base3_11712_leafM (List.take 32 base3_11712_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11712_chunk1 : Leaf.unkPartM base3_11712_leaf base3_11712_leafM (List.take 32 (List.drop 32 base3_11712_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11712_chunk2 : Leaf.unkPartM base3_11712_leaf base3_11712_leafM (List.take 32 (List.drop 64 base3_11712_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11712_chunk3 : Leaf.unkPartM base3_11712_leaf base3_11712_leafM (List.take 32 (List.drop 96 base3_11712_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11712_rest : Leaf.restPart base3_11712 base3_11712_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11712_checked : Leaf.check base3_11712 [] base3_11712_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11712) (ok := base3_11712_leaf) (chunks := [(List.take 32 base3_11712_U), (List.take 32 (List.drop 32 base3_11712_U)), (List.take 32 (List.drop 64 base3_11712_U)), (List.take 32 (List.drop 96 base3_11712_U))]) base3_11712_ok rfl ?_ base3_11712_leafM_ok ?_ base3_11712_rest
  · rw [base3_11712_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11712_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11712_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11712_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11712_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11713. A private group that is empty is not listed. -/
def base3_11713 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {1, 4}, {2, 5}, {4, 5}, {1, 3, 4}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 2, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11713_nz : NeZero base3_11713.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11713_U : List (Fin base3_11713.n × Fin base3_11713.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base3_11713_unknowns : base3_11713.unknownList = base3_11713_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11713_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 3 6), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.floor {2, 5} [0, 3, 6, 10]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 1 4), 1),
    (.pos (.sees 0 4 [5, 9, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11713_leafM : List (List ℕ) :=
  [[], [], [17], [], [1097], [], [], [], [], [14880]]

/-- The masks are those of the entries. -/
theorem base3_11713_leafM_ok : base3_11713_leafM = base3_11713_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11713_plainE : base3_11713.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11713_inj : Function.Injective base3_11713.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11713_ok : Leaf.okPart base3_11713 [] base3_11713_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11713_chunk0 : Leaf.unkPartM base3_11713_leaf base3_11713_leafM (List.take 32 base3_11713_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11713_chunk1 : Leaf.unkPartM base3_11713_leaf base3_11713_leafM (List.take 32 (List.drop 32 base3_11713_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11713_chunk2 : Leaf.unkPartM base3_11713_leaf base3_11713_leafM (List.take 32 (List.drop 64 base3_11713_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11713_chunk3 : Leaf.unkPartM base3_11713_leaf base3_11713_leafM (List.take 32 (List.drop 96 base3_11713_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11713_rest : Leaf.restPart base3_11713 base3_11713_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11713_checked : Leaf.check base3_11713 [] base3_11713_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11713) (ok := base3_11713_leaf) (chunks := [(List.take 32 base3_11713_U), (List.take 32 (List.drop 32 base3_11713_U)), (List.take 32 (List.drop 64 base3_11713_U)), (List.take 32 (List.drop 96 base3_11713_U))]) base3_11713_ok rfl ?_ base3_11713_leafM_ok ?_ base3_11713_rest
  · rw [base3_11713_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11713_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11713_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11713_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11713_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11714. A private group that is empty is not listed. -/
def base3_11714 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {1, 5}, {2, 4}, {2, 5}, {4, 5}, {1, 3, 4}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11714_nz : NeZero base3_11714.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11714_U : List (Fin base3_11714.n × Fin base3_11714.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (13 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (6 : Fin 15)), ((13 : Fin 15), (11 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (7 : Fin 15))]

theorem base3_11714_unknowns : base3_11714.unknownList = base3_11714_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11714_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.floor {3} [0, 4]), 3), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 3), (.pos (.floor {2, 4} [0, 3, 5, 10]), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 9, 11]), 1), (.pos (.contact 0 1), 2),
    (.pos (.contact 0 2), 2), (.pos (.contact 0 3), 1), (.pos (.contact 0 6), 1),
    (.pos (.nosilent 0 7 1 2), 2), (.pos (.nosilent 0 8 1 4), 3), (.pos (.pair 2 4 (none : Option (Fin 15))), 1),
    (.pos (.sees 0 4 [5, 10, 12, 13, 14]), 2), (.pos (.sees 0 5 [6, 9, 11, 12, 14]), 1), (.pos (.sees 2 4 [5, 10, 12, 13, 14]), 1),
    (.pos (.sees 3 3 [4, 8, 13, 14]), 1), (.pos (.sees 12 2 [3, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11714_leafM : List (List ℕ) :=
  [[], [], [], [17], [], [1065], [143], [2637], [], [], [], [], [], [], [], [29728], [23104], [29728], [24848], [3080]]

/-- The masks are those of the entries. -/
theorem base3_11714_leafM_ok : base3_11714_leafM = base3_11714_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11714_plainE : base3_11714.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11714_inj : Function.Injective base3_11714.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11714_ok : Leaf.okPart base3_11714 [] base3_11714_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11714_chunk0 : Leaf.unkPartM base3_11714_leaf base3_11714_leafM (List.take 32 base3_11714_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11714_chunk1 : Leaf.unkPartM base3_11714_leaf base3_11714_leafM (List.take 32 (List.drop 32 base3_11714_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11714_chunk2 : Leaf.unkPartM base3_11714_leaf base3_11714_leafM (List.take 32 (List.drop 64 base3_11714_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11714_chunk3 : Leaf.unkPartM base3_11714_leaf base3_11714_leafM (List.take 32 (List.drop 96 base3_11714_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_11714_chunk4 : Leaf.unkPartM base3_11714_leaf base3_11714_leafM (List.take 32 (List.drop 128 base3_11714_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11714_rest : Leaf.restPart base3_11714 base3_11714_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11714_checked : Leaf.check base3_11714 [] base3_11714_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11714) (ok := base3_11714_leaf) (chunks := [(List.take 32 base3_11714_U), (List.take 32 (List.drop 32 base3_11714_U)), (List.take 32 (List.drop 64 base3_11714_U)), (List.take 32 (List.drop 96 base3_11714_U)), (List.take 32 (List.drop 128 base3_11714_U))]) base3_11714_ok rfl ?_ base3_11714_leafM_ok ?_ base3_11714_rest
  · rw [base3_11714_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11714_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11714_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11714_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11714_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11714_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11715. A private group that is empty is not listed. -/
def base3_11715 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {2, 3}, {2, 5}, {4, 5}, {1, 3, 4}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11715_nz : NeZero base3_11715.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11715_U : List (Fin base3_11715.n × Fin base3_11715.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base3_11715_unknowns : base3_11715.unknownList = base3_11715_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11715_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 3), 1),
    (.pos (.floor {3} [0, 4]), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {2, 5} [0, 3, 6, 10]), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 8, 9]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 6), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.nosilent 0 8 1 4), 1), (.pos (.pair 1 5 (none : Option (Fin 14))), 1), (.pos (.nosilent 0 9 3 4), 1),
    (.pos (.sees 0 4 [5, 11, 12, 13]), 2), (.pos (.sees 1 5 [6, 10, 11, 13]), 1), (.pos (.sees 3 4 [5, 11, 12, 13]), 1),
    (.pos (.sees 12 0 [1, 7, 8]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11715_leafM : List (List ℕ) :=
  [[], [], [], [17], [], [1097], [143], [795], [], [], [], [], [], [], [], [14368], [11328], [14368], [386]]

/-- The masks are those of the entries. -/
theorem base3_11715_leafM_ok : base3_11715_leafM = base3_11715_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11715_plainE : base3_11715.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11715_inj : Function.Injective base3_11715.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11715_ok : Leaf.okPart base3_11715 [] base3_11715_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11715_chunk0 : Leaf.unkPartM base3_11715_leaf base3_11715_leafM (List.take 32 base3_11715_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11715_chunk1 : Leaf.unkPartM base3_11715_leaf base3_11715_leafM (List.take 32 (List.drop 32 base3_11715_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11715_chunk2 : Leaf.unkPartM base3_11715_leaf base3_11715_leafM (List.take 32 (List.drop 64 base3_11715_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11715_chunk3 : Leaf.unkPartM base3_11715_leaf base3_11715_leafM (List.take 32 (List.drop 96 base3_11715_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11715_rest : Leaf.restPart base3_11715 base3_11715_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11715_checked : Leaf.check base3_11715 [] base3_11715_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11715) (ok := base3_11715_leaf) (chunks := [(List.take 32 base3_11715_U), (List.take 32 (List.drop 32 base3_11715_U)), (List.take 32 (List.drop 64 base3_11715_U)), (List.take 32 (List.drop 96 base3_11715_U))]) base3_11715_ok rfl ?_ base3_11715_leafM_ok ?_ base3_11715_rest
  · rw [base3_11715_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11715_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11715_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11715_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11715_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11716. A private group that is empty is not listed. -/
def base3_11716 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {2, 4}, {2, 5}, {4, 5}, {1, 3, 4}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 2, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11716_nz : NeZero base3_11716.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11716_U : List (Fin base3_11716.n × Fin base3_11716.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base3_11716_unknowns : base3_11716.unknownList = base3_11716_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11716_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 3), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {0, 3} [0, 1, 4, 8]), 1), (.pos (.floor {2, 5} [0, 3, 6, 10]), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 9]), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 4), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 1 4), 1),
    (.pos (.sees 0 4 [5, 9, 11, 12, 13]), 1), (.pos (.sees 0 5 [6, 10, 11, 13]), 1), (.pos (.sees 1 5 [6, 10, 11, 13]), 1),
    (.pos (.sees 3 3 [4, 8, 12, 13]), 1), (.pos (.sees 11 2 [3, 9, 10]), 1), (.pos (.sees 12 0 [1, 7, 8]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11716_leafM : List (List ℕ) :=
  [[], [], [], [], [275], [1097], [143], [555], [], [], [], [], [14880], [11328], [11328], [12560], [1544], [386]]

/-- The masks are those of the entries. -/
theorem base3_11716_leafM_ok : base3_11716_leafM = base3_11716_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11716_plainE : base3_11716.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11716_inj : Function.Injective base3_11716.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11716_ok : Leaf.okPart base3_11716 [] base3_11716_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11716_chunk0 : Leaf.unkPartM base3_11716_leaf base3_11716_leafM (List.take 32 base3_11716_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11716_chunk1 : Leaf.unkPartM base3_11716_leaf base3_11716_leafM (List.take 32 (List.drop 32 base3_11716_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11716_chunk2 : Leaf.unkPartM base3_11716_leaf base3_11716_leafM (List.take 32 (List.drop 64 base3_11716_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11716_chunk3 : Leaf.unkPartM base3_11716_leaf base3_11716_leafM (List.take 32 (List.drop 96 base3_11716_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11716_rest : Leaf.restPart base3_11716 base3_11716_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11716_checked : Leaf.check base3_11716 [] base3_11716_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11716) (ok := base3_11716_leaf) (chunks := [(List.take 32 base3_11716_U), (List.take 32 (List.drop 32 base3_11716_U)), (List.take 32 (List.drop 64 base3_11716_U)), (List.take 32 (List.drop 96 base3_11716_U))]) base3_11716_ok rfl ?_ base3_11716_leafM_ok ?_ base3_11716_rest
  · rw [base3_11716_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11716_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11716_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11716_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11716_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11717. A private group that is empty is not listed. -/
def base3_11717 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {2, 4}, {2, 5}, {3, 5}, {4, 5}, {1, 3, 4}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11717_nz : NeZero base3_11717.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11717_U : List (Fin base3_11717.n × Fin base3_11717.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (6 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (7 : Fin 15))]

theorem base3_11717_unknowns : base3_11717.unknownList = base3_11717_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11717_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 1), 1), (.pos (.cap 3), 1),
    (.pos (.cap 4), 1), (.pos (.paircap 10 13), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 4), (.pos (.floor {0, 2} [0, 1, 3]), 1), (.pos (.floor {0, 3} [0, 1, 4, 8]), 2),
    (.pos (.floor {2, 3} [0, 3, 4]), 1), (.pos (.floor {2, 4} [0, 3, 5, 9]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1),
    (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 11]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 3),
    (.pos (.contact 0 6), 2), (.pos (.nosilent 0 7 1 2), 3), (.pos (.nosilent 0 8 1 4), 2),
    (.pos (.pair 1 5 (none : Option (Fin 15))), 1), (.pos (.sees 0 4 [5, 9, 12, 13, 14]), 3), (.pos (.sees 0 5 [6, 10, 11, 12, 14]), 1),
    (.pos (.sees 1 5 [6, 10, 11, 12, 14]), 1), (.pos (.sees 4 1 [2, 7, 13]), 1), (.pos (.sees 4 4 [5, 9, 12, 13, 14]), 1),
    (.pos (.sees 12 2 [3, 9, 10]), 1), (.pos (.sees 13 0 [1, 7, 8]), 1), (.pos (.sees 13 2 [3, 9, 10]), 1),
    (.pos (.sees 14 2 [3, 9, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11717_leafM : List (List ℕ) :=
  [[], [], [], [], [], [17], [], [11], [275], [25], [553], [143], [3161], [], [], [], [], [], [], [29216], [23616], [23616], [8324], [29216], [1544], [386], [1544], [1544]]

/-- The masks are those of the entries. -/
theorem base3_11717_leafM_ok : base3_11717_leafM = base3_11717_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11717_plainE : base3_11717.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11717_inj : Function.Injective base3_11717.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11717_ok : Leaf.okPart base3_11717 [] base3_11717_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11717_chunk0 : Leaf.unkPartM base3_11717_leaf base3_11717_leafM (List.take 32 base3_11717_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11717_chunk1 : Leaf.unkPartM base3_11717_leaf base3_11717_leafM (List.take 32 (List.drop 32 base3_11717_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11717_chunk2 : Leaf.unkPartM base3_11717_leaf base3_11717_leafM (List.take 32 (List.drop 64 base3_11717_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11717_chunk3 : Leaf.unkPartM base3_11717_leaf base3_11717_leafM (List.take 32 (List.drop 96 base3_11717_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_11717_chunk4 : Leaf.unkPartM base3_11717_leaf base3_11717_leafM (List.take 32 (List.drop 128 base3_11717_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11717_rest : Leaf.restPart base3_11717 base3_11717_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11717_checked : Leaf.check base3_11717 [] base3_11717_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11717) (ok := base3_11717_leaf) (chunks := [(List.take 32 base3_11717_U), (List.take 32 (List.drop 32 base3_11717_U)), (List.take 32 (List.drop 64 base3_11717_U)), (List.take 32 (List.drop 96 base3_11717_U)), (List.take 32 (List.drop 128 base3_11717_U))]) base3_11717_ok rfl ?_ base3_11717_leafM_ok ?_ base3_11717_rest
  · rw [base3_11717_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11717_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11717_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11717_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11717_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11717_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11718. A private group that is empty is not listed. -/
def base3_11718 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {2, 4}, {2, 5}, {4, 5}, {1, 3, 4}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11718_nz : NeZero base3_11718.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11718_U : List (Fin base3_11718.n × Fin base3_11718.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base3_11718_unknowns : base3_11718.unknownList = base3_11718_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11718_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 1), 1), (.pos (.cap 3), 1),
    (.pos (.floor {3} [0, 4]), 3), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 4), (.pos (.floor {0, 2} [0, 1, 3]), 1),
    (.pos (.floor {0, 3} [0, 1, 4, 8]), 1), (.pos (.floor {2, 4} [0, 3, 5, 9]), 1), (.pos (.floor {2, 5} [0, 3, 6, 10]), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 3),
    (.pos (.contact 0 3), 1), (.pos (.contact 0 6), 2), (.pos (.nosilent 0 7 1 2), 3),
    (.pos (.nosilent 0 8 1 4), 3), (.pos (.pair 1 5 (none : Option (Fin 14))), 1), (.pos (.sees 0 4 [5, 9, 11, 12, 13]), 3),
    (.pos (.sees 0 5 [6, 10, 11, 13]), 1), (.pos (.sees 1 5 [6, 10, 11, 13]), 1), (.pos (.sees 3 3 [4, 8, 12, 13]), 1),
    (.pos (.sees 11 2 [3, 9, 10]), 1), (.pos (.sees 12 0 [1, 7, 8]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11718_leafM : List (List ℕ) :=
  [[], [], [], [17], [], [11], [275], [553], [1097], [143], [], [], [], [], [], [], [], [14880], [11328], [11328], [12560], [1544], [386]]

/-- The masks are those of the entries. -/
theorem base3_11718_leafM_ok : base3_11718_leafM = base3_11718_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11718_plainE : base3_11718.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11718_inj : Function.Injective base3_11718.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11718_ok : Leaf.okPart base3_11718 [] base3_11718_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11718_chunk0 : Leaf.unkPartM base3_11718_leaf base3_11718_leafM (List.take 32 base3_11718_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11718_chunk1 : Leaf.unkPartM base3_11718_leaf base3_11718_leafM (List.take 32 (List.drop 32 base3_11718_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11718_chunk2 : Leaf.unkPartM base3_11718_leaf base3_11718_leafM (List.take 32 (List.drop 64 base3_11718_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11718_chunk3 : Leaf.unkPartM base3_11718_leaf base3_11718_leafM (List.take 32 (List.drop 96 base3_11718_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11718_rest : Leaf.restPart base3_11718 base3_11718_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11718_checked : Leaf.check base3_11718 [] base3_11718_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11718) (ok := base3_11718_leaf) (chunks := [(List.take 32 base3_11718_U), (List.take 32 (List.drop 32 base3_11718_U)), (List.take 32 (List.drop 64 base3_11718_U)), (List.take 32 (List.drop 96 base3_11718_U))]) base3_11718_ok rfl ?_ base3_11718_leafM_ok ?_ base3_11718_rest
  · rw [base3_11718_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11718_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11718_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11718_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11718_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11719. A private group that is empty is not listed. -/
def base3_11719 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {2, 5}, {3, 4}, {4, 5}, {1, 3, 4}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 2, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11719_nz : NeZero base3_11719.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11719_U : List (Fin base3_11719.n × Fin base3_11719.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base3_11719_unknowns : base3_11719.unknownList = base3_11719_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11719_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 3 6), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.floor {2, 5} [0, 3, 6, 9]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 1 4), 1),
    (.pos (.sees 0 4 [5, 10, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11719_leafM : List (List ℕ) :=
  [[], [], [17], [], [585], [], [], [], [], [15392]]

/-- The masks are those of the entries. -/
theorem base3_11719_leafM_ok : base3_11719_leafM = base3_11719_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11719_plainE : base3_11719.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11719_inj : Function.Injective base3_11719.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11719_ok : Leaf.okPart base3_11719 [] base3_11719_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11719_chunk0 : Leaf.unkPartM base3_11719_leaf base3_11719_leafM (List.take 32 base3_11719_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11719_chunk1 : Leaf.unkPartM base3_11719_leaf base3_11719_leafM (List.take 32 (List.drop 32 base3_11719_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11719_chunk2 : Leaf.unkPartM base3_11719_leaf base3_11719_leafM (List.take 32 (List.drop 64 base3_11719_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11719_chunk3 : Leaf.unkPartM base3_11719_leaf base3_11719_leafM (List.take 32 (List.drop 96 base3_11719_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11719_rest : Leaf.restPart base3_11719 base3_11719_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11719_checked : Leaf.check base3_11719 [] base3_11719_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11719) (ok := base3_11719_leaf) (chunks := [(List.take 32 base3_11719_U), (List.take 32 (List.drop 32 base3_11719_U)), (List.take 32 (List.drop 64 base3_11719_U)), (List.take 32 (List.drop 96 base3_11719_U))]) base3_11719_ok rfl ?_ base3_11719_leafM_ok ?_ base3_11719_rest
  · rw [base3_11719_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11719_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11719_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11719_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11719_chunk3

end Erdos151
