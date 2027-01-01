import MathProofs.Erdos151.RamseyClassFast

/-! Representatives 4640 to 4659 of the count triple (7, 19, 37) at 131 edges.
Every representative is a configuration with one leaf whose certificate the kernel
checks in parts: the entries, the unknowns in chunks (by the values of their positions and
the bit masks of their lists), and the remaining conditions. The unknowns are listed once;
the chunks are cuts of that list. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4640. A private group that is empty is not listed. -/
def base3_4640 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {1, 4}, {2, 3}, {2, 5}, {3, 5}, {4, 5}, {0, 1, 3, 5}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_4640_nz : NeZero base3_4640.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_4640_U : List (Fin base3_4640.n × Fin base3_4640.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (5 : Fin 14))]

theorem base3_4640_unknowns : base3_4640.unknownList = base3_4640_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_4640_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 5), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.floor {0, 4} [0, 1, 5, 7]), 1), (.pos (.floor {1, 4} [0, 2, 5, 8]), 1), (.pos (.floor {3, 4} [0, 4, 5]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 2),
    (.pos (.nosilent 0 7 1 5), 1), (.pos (.nosilent 0 8 2 5), 1), (.pos (.nosilent 0 9 3 4), 2),
    (.pos (.pair 3 5 (none : Option (Fin 14))), 1), (.pos (.sees 0 5 [6, 10, 11, 12, 13]), 2), (.pos (.sees 5 5 [6, 10, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_4640_leafM : List (List ℕ) :=
  [[], [], [17], [163], [293], [49], [], [], [], [], [], [], [], [15424], [15424]]

/-- The masks are those of the entries. -/
theorem base3_4640_leafM_ok : base3_4640_leafM = base3_4640_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_4640_plainE : base3_4640.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_4640_inj : Function.Injective base3_4640.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_4640_ok : Leaf.okPart base3_4640 [] base3_4640_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_4640_chunk0 : Leaf.unkPartM base3_4640_leaf base3_4640_leafM (List.take 32 base3_4640_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_4640_chunk1 : Leaf.unkPartM base3_4640_leaf base3_4640_leafM (List.take 32 (List.drop 32 base3_4640_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_4640_chunk2 : Leaf.unkPartM base3_4640_leaf base3_4640_leafM (List.take 32 (List.drop 64 base3_4640_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_4640_chunk3 : Leaf.unkPartM base3_4640_leaf base3_4640_leafM (List.take 32 (List.drop 96 base3_4640_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_4640_rest : Leaf.restPart base3_4640 base3_4640_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_4640_checked : Leaf.check base3_4640 [] base3_4640_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_4640) (ok := base3_4640_leaf) (chunks := [(List.take 32 base3_4640_U), (List.take 32 (List.drop 32 base3_4640_U)), (List.take 32 (List.drop 64 base3_4640_U)), (List.take 32 (List.drop 96 base3_4640_U))]) base3_4640_ok rfl ?_ base3_4640_leafM_ok ?_ base3_4640_rest
  · rw [base3_4640_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4640_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4640_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4640_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_4640_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4641. A private group that is empty is not listed. -/
def base3_4641 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {1, 4}, {2, 3}, {2, 5}, {3, 5}, {4, 5}, {0, 1, 3, 5}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_4641_nz : NeZero base3_4641.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_4641_U : List (Fin base3_4641.n × Fin base3_4641.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (5 : Fin 14))]

theorem base3_4641_unknowns : base3_4641.unknownList = base3_4641_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_4641_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 7 1 5), 1), (.pos (.nosilent 0 8 2 5), 1), (.pos (.nosilent 0 9 3 4), 1),
    (.pos (.sees 0 5 [6, 10, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_4641_leafM : List (List ℕ) :=
  [[], [17], [33], [], [], [], [], [], [], [15424]]

/-- The masks are those of the entries. -/
theorem base3_4641_leafM_ok : base3_4641_leafM = base3_4641_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_4641_plainE : base3_4641.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_4641_inj : Function.Injective base3_4641.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_4641_ok : Leaf.okPart base3_4641 [] base3_4641_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_4641_chunk0 : Leaf.unkPartM base3_4641_leaf base3_4641_leafM (List.take 32 base3_4641_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_4641_chunk1 : Leaf.unkPartM base3_4641_leaf base3_4641_leafM (List.take 32 (List.drop 32 base3_4641_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_4641_chunk2 : Leaf.unkPartM base3_4641_leaf base3_4641_leafM (List.take 32 (List.drop 64 base3_4641_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_4641_chunk3 : Leaf.unkPartM base3_4641_leaf base3_4641_leafM (List.take 32 (List.drop 96 base3_4641_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_4641_rest : Leaf.restPart base3_4641 base3_4641_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_4641_checked : Leaf.check base3_4641 [] base3_4641_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_4641) (ok := base3_4641_leaf) (chunks := [(List.take 32 base3_4641_U), (List.take 32 (List.drop 32 base3_4641_U)), (List.take 32 (List.drop 64 base3_4641_U)), (List.take 32 (List.drop 96 base3_4641_U))]) base3_4641_ok rfl ?_ base3_4641_leafM_ok ?_ base3_4641_rest
  · rw [base3_4641_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4641_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4641_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4641_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_4641_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4642. A private group that is empty is not listed. -/
def base3_4642 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {1, 4}, {2, 4}, {2, 5}, {3, 5}, {0, 1, 3, 5}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 1, 2, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_4642_nz : NeZero base3_4642.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_4642_U : List (Fin base3_4642.n × Fin base3_4642.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (9 : Fin 13))]

theorem base3_4642_unknowns : base3_4642.unknownList = base3_4642_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_4642_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 5), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.floor {0, 4} [0, 1, 5, 7]), 1), (.pos (.floor {1, 4} [0, 2, 5, 8]), 1), (.pos (.floor {2, 4} [0, 3, 5, 9]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.contact 0 4), 1), (.pos (.nosilent 0 7 1 5), 1), (.pos (.nosilent 0 8 2 5), 1),
    (.pos (.nosilent 0 9 3 5), 1), (.pos (.pair 4 5 (none : Option (Fin 13))), 1), (.pos (.sees 0 5 [6, 10, 11, 12]), 2),
    (.pos (.sees 5 5 [6, 10, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_4642_leafM : List (List ℕ) :=
  [[], [], [17], [163], [293], [553], [], [], [], [], [], [], [], [], [7232], [7232]]

/-- The masks are those of the entries. -/
theorem base3_4642_leafM_ok : base3_4642_leafM = base3_4642_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_4642_plainE : base3_4642.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_4642_inj : Function.Injective base3_4642.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_4642_ok : Leaf.okPart base3_4642 [] base3_4642_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_4642_chunk0 : Leaf.unkPartM base3_4642_leaf base3_4642_leafM (List.take 32 base3_4642_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_4642_chunk1 : Leaf.unkPartM base3_4642_leaf base3_4642_leafM (List.take 32 (List.drop 32 base3_4642_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_4642_chunk2 : Leaf.unkPartM base3_4642_leaf base3_4642_leafM (List.take 32 (List.drop 64 base3_4642_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_4642_chunk3 : Leaf.unkPartM base3_4642_leaf base3_4642_leafM (List.take 32 (List.drop 96 base3_4642_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_4642_rest : Leaf.restPart base3_4642 base3_4642_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_4642_checked : Leaf.check base3_4642 [] base3_4642_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_4642) (ok := base3_4642_leaf) (chunks := [(List.take 32 base3_4642_U), (List.take 32 (List.drop 32 base3_4642_U)), (List.take 32 (List.drop 64 base3_4642_U)), (List.take 32 (List.drop 96 base3_4642_U))]) base3_4642_ok rfl ?_ base3_4642_leafM_ok ?_ base3_4642_rest
  · rw [base3_4642_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4642_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4642_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4642_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_4642_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4643. A private group that is empty is not listed. -/
def base3_4643 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {1, 4}, {2, 4}, {2, 5}, {3, 5}, {0, 1, 3, 5}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_4643_nz : NeZero base3_4643.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_4643_U : List (Fin base3_4643.n × Fin base3_4643.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (9 : Fin 13))]

theorem base3_4643_unknowns : base3_4643.unknownList = base3_4643_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_4643_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 5), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.floor {0, 4} [0, 1, 5, 7]), 1), (.pos (.floor {1, 4} [0, 2, 5, 8]), 1), (.pos (.floor {2, 4} [0, 3, 5, 9]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.contact 0 4), 1), (.pos (.nosilent 0 7 1 5), 1), (.pos (.nosilent 0 8 2 5), 1),
    (.pos (.nosilent 0 9 3 5), 1), (.pos (.pair 4 5 (none : Option (Fin 13))), 1), (.pos (.sees 0 5 [6, 10, 11, 12]), 2),
    (.pos (.sees 5 5 [6, 10, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_4643_leafM : List (List ℕ) :=
  [[], [], [17], [163], [293], [553], [], [], [], [], [], [], [], [], [7232], [7232]]

/-- The masks are those of the entries. -/
theorem base3_4643_leafM_ok : base3_4643_leafM = base3_4643_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_4643_plainE : base3_4643.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_4643_inj : Function.Injective base3_4643.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_4643_ok : Leaf.okPart base3_4643 [] base3_4643_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_4643_chunk0 : Leaf.unkPartM base3_4643_leaf base3_4643_leafM (List.take 32 base3_4643_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_4643_chunk1 : Leaf.unkPartM base3_4643_leaf base3_4643_leafM (List.take 32 (List.drop 32 base3_4643_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_4643_chunk2 : Leaf.unkPartM base3_4643_leaf base3_4643_leafM (List.take 32 (List.drop 64 base3_4643_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_4643_chunk3 : Leaf.unkPartM base3_4643_leaf base3_4643_leafM (List.take 32 (List.drop 96 base3_4643_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_4643_rest : Leaf.restPart base3_4643 base3_4643_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_4643_checked : Leaf.check base3_4643 [] base3_4643_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_4643) (ok := base3_4643_leaf) (chunks := [(List.take 32 base3_4643_U), (List.take 32 (List.drop 32 base3_4643_U)), (List.take 32 (List.drop 64 base3_4643_U)), (List.take 32 (List.drop 96 base3_4643_U))]) base3_4643_ok rfl ?_ base3_4643_leafM_ok ?_ base3_4643_rest
  · rw [base3_4643_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4643_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4643_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4643_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_4643_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4644. A private group that is empty is not listed. -/
def base3_4644 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {1, 4}, {2, 4}, {2, 5}, {3, 5}, {4, 5}, {0, 1, 3, 5}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_4644_nz : NeZero base3_4644.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_4644_U : List (Fin base3_4644.n × Fin base3_4644.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base3_4644_unknowns : base3_4644.unknownList = base3_4644_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_4644_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 5), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.floor {0, 4} [0, 1, 5, 7]), 1), (.pos (.floor {1, 4} [0, 2, 5, 8]), 1), (.pos (.floor {2, 4} [0, 3, 5, 9]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.contact 0 4), 1), (.pos (.nosilent 0 7 1 5), 1), (.pos (.nosilent 0 8 2 5), 1),
    (.pos (.nosilent 0 9 3 5), 1), (.pos (.pair 4 5 (none : Option (Fin 14))), 1), (.pos (.sees 0 5 [6, 10, 11, 12, 13]), 2),
    (.pos (.sees 5 5 [6, 10, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_4644_leafM : List (List ℕ) :=
  [[], [], [17], [163], [293], [553], [], [], [], [], [], [], [], [], [15424], [15424]]

/-- The masks are those of the entries. -/
theorem base3_4644_leafM_ok : base3_4644_leafM = base3_4644_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_4644_plainE : base3_4644.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_4644_inj : Function.Injective base3_4644.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_4644_ok : Leaf.okPart base3_4644 [] base3_4644_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_4644_chunk0 : Leaf.unkPartM base3_4644_leaf base3_4644_leafM (List.take 32 base3_4644_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_4644_chunk1 : Leaf.unkPartM base3_4644_leaf base3_4644_leafM (List.take 32 (List.drop 32 base3_4644_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_4644_chunk2 : Leaf.unkPartM base3_4644_leaf base3_4644_leafM (List.take 32 (List.drop 64 base3_4644_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_4644_chunk3 : Leaf.unkPartM base3_4644_leaf base3_4644_leafM (List.take 32 (List.drop 96 base3_4644_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_4644_rest : Leaf.restPart base3_4644 base3_4644_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_4644_checked : Leaf.check base3_4644 [] base3_4644_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_4644) (ok := base3_4644_leaf) (chunks := [(List.take 32 base3_4644_U), (List.take 32 (List.drop 32 base3_4644_U)), (List.take 32 (List.drop 64 base3_4644_U)), (List.take 32 (List.drop 96 base3_4644_U))]) base3_4644_ok rfl ?_ base3_4644_leafM_ok ?_ base3_4644_rest
  · rw [base3_4644_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4644_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4644_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4644_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_4644_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4645. A private group that is empty is not listed. -/
def base3_4645 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {1, 4}, {2, 5}, {3, 4}, {3, 5}, {0, 1, 3, 5}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 3, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_4645_nz : NeZero base3_4645.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_4645_U : List (Fin base3_4645.n × Fin base3_4645.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (5 : Fin 13))]

theorem base3_4645_unknowns : base3_4645.unknownList = base3_4645_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_4645_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 5), 1), (.pos (.paircap 3 6), 1),
    (.pos (.floor {0, 4} [0, 1, 5, 7]), 1), (.pos (.floor {1, 4} [0, 2, 5, 8]), 1), (.pos (.floor {2, 5} [0, 3, 6, 9]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 10]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 5), 1), (.pos (.nosilent 0 8 2 5), 1),
    (.pos (.pair 3 5 (none : Option (Fin 13))), 1), (.pos (.sees 0 3 [4, 10, 11, 12]), 1), (.pos (.sees 0 5 [6, 9, 11, 12]), 1),
    (.pos (.sees 5 5 [6, 9, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_4645_leafM : List (List ℕ) :=
  [[], [], [], [163], [293], [585], [1073], [], [], [], [], [], [], [7184], [6720], [6720]]

/-- The masks are those of the entries. -/
theorem base3_4645_leafM_ok : base3_4645_leafM = base3_4645_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_4645_plainE : base3_4645.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_4645_inj : Function.Injective base3_4645.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_4645_ok : Leaf.okPart base3_4645 [] base3_4645_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_4645_chunk0 : Leaf.unkPartM base3_4645_leaf base3_4645_leafM (List.take 32 base3_4645_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_4645_chunk1 : Leaf.unkPartM base3_4645_leaf base3_4645_leafM (List.take 32 (List.drop 32 base3_4645_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_4645_chunk2 : Leaf.unkPartM base3_4645_leaf base3_4645_leafM (List.take 32 (List.drop 64 base3_4645_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_4645_chunk3 : Leaf.unkPartM base3_4645_leaf base3_4645_leafM (List.take 32 (List.drop 96 base3_4645_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_4645_rest : Leaf.restPart base3_4645 base3_4645_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_4645_checked : Leaf.check base3_4645 [] base3_4645_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_4645) (ok := base3_4645_leaf) (chunks := [(List.take 32 base3_4645_U), (List.take 32 (List.drop 32 base3_4645_U)), (List.take 32 (List.drop 64 base3_4645_U)), (List.take 32 (List.drop 96 base3_4645_U))]) base3_4645_ok rfl ?_ base3_4645_leafM_ok ?_ base3_4645_rest
  · rw [base3_4645_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4645_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4645_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4645_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_4645_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4646. A private group that is empty is not listed. -/
def base3_4646 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {1, 4}, {2, 5}, {3, 4}, {3, 5}, {0, 1, 3, 5}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 2, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_4646_nz : NeZero base3_4646.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_4646_U : List (Fin base3_4646.n × Fin base3_4646.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (5 : Fin 13))]

theorem base3_4646_unknowns : base3_4646.unknownList = base3_4646_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_4646_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 5), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.floor {0, 4} [0, 1, 5, 7]), 1), (.pos (.floor {1, 4} [0, 2, 5, 8]), 1), (.pos (.floor {3, 4} [0, 4, 5, 10]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 2),
    (.pos (.nosilent 0 7 1 5), 1), (.pos (.nosilent 0 8 2 5), 1), (.pos (.pair 3 5 (none : Option (Fin 13))), 1),
    (.pos (.sees 0 5 [6, 9, 11, 12]), 2), (.pos (.sees 5 5 [6, 9, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_4646_leafM : List (List ℕ) :=
  [[], [], [17], [163], [293], [1073], [], [], [], [], [], [], [6720], [6720]]

/-- The masks are those of the entries. -/
theorem base3_4646_leafM_ok : base3_4646_leafM = base3_4646_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_4646_plainE : base3_4646.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_4646_inj : Function.Injective base3_4646.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_4646_ok : Leaf.okPart base3_4646 [] base3_4646_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_4646_chunk0 : Leaf.unkPartM base3_4646_leaf base3_4646_leafM (List.take 32 base3_4646_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_4646_chunk1 : Leaf.unkPartM base3_4646_leaf base3_4646_leafM (List.take 32 (List.drop 32 base3_4646_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_4646_chunk2 : Leaf.unkPartM base3_4646_leaf base3_4646_leafM (List.take 32 (List.drop 64 base3_4646_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_4646_chunk3 : Leaf.unkPartM base3_4646_leaf base3_4646_leafM (List.take 32 (List.drop 96 base3_4646_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_4646_rest : Leaf.restPart base3_4646 base3_4646_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_4646_checked : Leaf.check base3_4646 [] base3_4646_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_4646) (ok := base3_4646_leaf) (chunks := [(List.take 32 base3_4646_U), (List.take 32 (List.drop 32 base3_4646_U)), (List.take 32 (List.drop 64 base3_4646_U)), (List.take 32 (List.drop 96 base3_4646_U))]) base3_4646_ok rfl ?_ base3_4646_leafM_ok ?_ base3_4646_rest
  · rw [base3_4646_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4646_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4646_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4646_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_4646_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4647. A private group that is empty is not listed. -/
def base3_4647 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {1, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 3, 5}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 2, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_4647_nz : NeZero base3_4647.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_4647_U : List (Fin base3_4647.n × Fin base3_4647.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (5 : Fin 14))]

theorem base3_4647_unknowns : base3_4647.unknownList = base3_4647_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_4647_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 5), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.floor {0, 4} [0, 1, 5, 7]), 1), (.pos (.floor {1, 4} [0, 2, 5, 8]), 1), (.pos (.floor {3, 4} [0, 4, 5, 10]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 2),
    (.pos (.nosilent 0 7 1 5), 1), (.pos (.nosilent 0 8 2 5), 1), (.pos (.pair 3 5 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 5 [6, 9, 11, 12, 13]), 2), (.pos (.sees 5 5 [6, 9, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_4647_leafM : List (List ℕ) :=
  [[], [], [17], [163], [293], [1073], [], [], [], [], [], [], [14912], [14912]]

/-- The masks are those of the entries. -/
theorem base3_4647_leafM_ok : base3_4647_leafM = base3_4647_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_4647_plainE : base3_4647.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_4647_inj : Function.Injective base3_4647.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_4647_ok : Leaf.okPart base3_4647 [] base3_4647_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_4647_chunk0 : Leaf.unkPartM base3_4647_leaf base3_4647_leafM (List.take 32 base3_4647_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_4647_chunk1 : Leaf.unkPartM base3_4647_leaf base3_4647_leafM (List.take 32 (List.drop 32 base3_4647_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_4647_chunk2 : Leaf.unkPartM base3_4647_leaf base3_4647_leafM (List.take 32 (List.drop 64 base3_4647_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_4647_chunk3 : Leaf.unkPartM base3_4647_leaf base3_4647_leafM (List.take 32 (List.drop 96 base3_4647_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_4647_rest : Leaf.restPart base3_4647 base3_4647_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_4647_checked : Leaf.check base3_4647 [] base3_4647_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_4647) (ok := base3_4647_leaf) (chunks := [(List.take 32 base3_4647_U), (List.take 32 (List.drop 32 base3_4647_U)), (List.take 32 (List.drop 64 base3_4647_U)), (List.take 32 (List.drop 96 base3_4647_U))]) base3_4647_ok rfl ?_ base3_4647_leafM_ok ?_ base3_4647_rest
  · rw [base3_4647_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4647_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4647_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4647_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_4647_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4648. A private group that is empty is not listed. -/
def base3_4648 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {1, 4}, {2, 5}, {3, 5}, {4, 5}, {0, 1, 3, 5}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 2, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_4648_nz : NeZero base3_4648.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_4648_U : List (Fin base3_4648.n × Fin base3_4648.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (5 : Fin 13))]

theorem base3_4648_unknowns : base3_4648.unknownList = base3_4648_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_4648_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 5), 1), (.pos (.cap 6), 1),
    (.pos (.cap 11), 1), (.pos (.floor {3} [0, 4]), 2), (.pos (.floor {0, 4} [0, 1, 5, 7]), 1),
    (.pos (.floor {1, 4} [0, 2, 5, 8]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 9, 11]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 10, 11]), 1),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 2), (.pos (.contact 0 3), 2),
    (.pos (.nosilent 0 7 1 5), 2), (.pos (.nosilent 0 8 2 5), 2), (.pos (.sees 0 5 [6, 9, 10, 11, 12]), 2),
    (.pos (.sees 6 0 [1, 7, 12]), 1), (.pos (.sees 6 1 [2, 8, 12]), 1), (.pos (.sees 11 0 [1, 7, 12]), 1),
    (.pos (.sees 11 1 [2, 8, 12]), 1), (.pos (.sees 12 4 [5, 7, 8, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_4648_leafM : List (List ℕ) :=
  [[], [], [], [], [17], [163], [293], [2665], [3185], [], [], [], [], [], [7744], [4226], [4356], [4226], [4356], [2464]]

/-- The masks are those of the entries. -/
theorem base3_4648_leafM_ok : base3_4648_leafM = base3_4648_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_4648_plainE : base3_4648.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_4648_inj : Function.Injective base3_4648.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_4648_ok : Leaf.okPart base3_4648 [] base3_4648_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_4648_chunk0 : Leaf.unkPartM base3_4648_leaf base3_4648_leafM (List.take 32 base3_4648_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_4648_chunk1 : Leaf.unkPartM base3_4648_leaf base3_4648_leafM (List.take 32 (List.drop 32 base3_4648_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_4648_chunk2 : Leaf.unkPartM base3_4648_leaf base3_4648_leafM (List.take 32 (List.drop 64 base3_4648_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_4648_chunk3 : Leaf.unkPartM base3_4648_leaf base3_4648_leafM (List.take 32 (List.drop 96 base3_4648_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_4648_rest : Leaf.restPart base3_4648 base3_4648_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_4648_checked : Leaf.check base3_4648 [] base3_4648_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_4648) (ok := base3_4648_leaf) (chunks := [(List.take 32 base3_4648_U), (List.take 32 (List.drop 32 base3_4648_U)), (List.take 32 (List.drop 64 base3_4648_U)), (List.take 32 (List.drop 96 base3_4648_U))]) base3_4648_ok rfl ?_ base3_4648_leafM_ok ?_ base3_4648_rest
  · rw [base3_4648_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4648_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4648_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4648_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_4648_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4649. A private group that is empty is not listed. -/
def base3_4649 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {1, 5}, {2, 3}, {4, 5}, {0, 1, 3, 5}],
   [7, 4, 4, 4, 3, 3, 1, 1, 2, 2, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_4649_nz : NeZero base3_4649.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_4649_U : List (Fin base3_4649.n × Fin base3_4649.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (7 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (8 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (11 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (8 : Fin 12)), ((4 : Fin 12), (10 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (9 : Fin 12)), ((5 : Fin 12), (11 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (2 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (9 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (3 : Fin 12)), ((8 : Fin 12), (4 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (7 : Fin 12)), ((8 : Fin 12), (9 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (5 : Fin 12)), ((9 : Fin 12), (6 : Fin 12)), ((9 : Fin 12), (7 : Fin 12)), ((9 : Fin 12), (8 : Fin 12)), ((9 : Fin 12), (10 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (4 : Fin 12)), ((10 : Fin 12), (9 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (3 : Fin 12)), ((11 : Fin 12), (5 : Fin 12))]

theorem base3_4649_unknowns : base3_4649.unknownList = base3_4649_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_4649_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.impossibleFloor {2, 3} [0, 3, 4, 9]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 5), 1), (.pos (.nosilent 0 9 3 4), 1),
    (.pos (.sees 0 5 [6, 8, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_4649_leafM : List (List ℕ) :=
  [[], [17], [33], [], [], [], [], [], [], [3392]]

/-- The masks are those of the entries. -/
theorem base3_4649_leafM_ok : base3_4649_leafM = base3_4649_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_4649_plainE : base3_4649.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_4649_inj : Function.Injective base3_4649.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_4649_ok : Leaf.okPart base3_4649 [] base3_4649_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_4649_chunk0 : Leaf.unkPartM base3_4649_leaf base3_4649_leafM (List.take 32 base3_4649_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_4649_chunk1 : Leaf.unkPartM base3_4649_leaf base3_4649_leafM (List.take 32 (List.drop 32 base3_4649_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_4649_chunk2 : Leaf.unkPartM base3_4649_leaf base3_4649_leafM (List.take 32 (List.drop 64 base3_4649_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_4649_chunk3 : Leaf.unkPartM base3_4649_leaf base3_4649_leafM (List.take 32 (List.drop 96 base3_4649_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_4649_rest : Leaf.restPart base3_4649 base3_4649_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_4649_checked : Leaf.check base3_4649 [] base3_4649_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_4649) (ok := base3_4649_leaf) (chunks := [(List.take 32 base3_4649_U), (List.take 32 (List.drop 32 base3_4649_U)), (List.take 32 (List.drop 64 base3_4649_U)), (List.take 32 (List.drop 96 base3_4649_U))]) base3_4649_ok rfl ?_ base3_4649_leafM_ok ?_ base3_4649_rest
  · rw [base3_4649_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4649_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4649_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4649_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_4649_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4650. A private group that is empty is not listed. -/
def base3_4650 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {1, 5}, {2, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 1, 3, 5}],
   [7, 4, 4, 4, 3, 3, 1, 1, 2, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_4650_nz : NeZero base3_4650.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_4650_U : List (Fin base3_4650.n × Fin base3_4650.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (10 : Fin 14))]

theorem base3_4650_unknowns : base3_4650.unknownList = base3_4650_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_4650_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 3), 1), (.pos (.cap 5), 1),
    (.pos (.floor {0, 2} [0, 1, 3]), 1), (.pos (.floor {0, 4} [0, 1, 5, 7]), 1), (.pos (.floor {1, 2} [0, 2, 3]), 1),
    (.pos (.floor {1, 4} [0, 2, 5]), 1), (.pos (.floor {2, 3} [0, 3, 4, 9]), 1), (.pos (.floor {2, 4} [0, 3, 5, 10]), 2),
    (.pos (.floor {3, 4} [0, 4, 5]), 1), (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 2),
    (.pos (.contact 0 4), 2), (.pos (.nosilent 0 7 1 5), 3), (.pos (.nosilent 0 9 3 4), 3),
    (.pos (.nosilent 0 10 3 5), 2), (.pos (.sees 0 5 [6, 8, 11, 12, 13]), 4), (.pos (.sees 3 5 [6, 8, 11, 12, 13]), 1),
    (.pos (.sees 5 5 [6, 8, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_4650_leafM : List (List ℕ) :=
  [[], [], [], [11], [163], [13], [37], [537], [1065], [49], [], [], [], [], [], [], [14656], [14656], [14656]]

/-- The masks are those of the entries. -/
theorem base3_4650_leafM_ok : base3_4650_leafM = base3_4650_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_4650_plainE : base3_4650.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_4650_inj : Function.Injective base3_4650.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_4650_ok : Leaf.okPart base3_4650 [] base3_4650_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_4650_chunk0 : Leaf.unkPartM base3_4650_leaf base3_4650_leafM (List.take 32 base3_4650_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_4650_chunk1 : Leaf.unkPartM base3_4650_leaf base3_4650_leafM (List.take 32 (List.drop 32 base3_4650_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_4650_chunk2 : Leaf.unkPartM base3_4650_leaf base3_4650_leafM (List.take 32 (List.drop 64 base3_4650_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_4650_chunk3 : Leaf.unkPartM base3_4650_leaf base3_4650_leafM (List.take 32 (List.drop 96 base3_4650_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_4650_rest : Leaf.restPart base3_4650 base3_4650_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_4650_checked : Leaf.check base3_4650 [] base3_4650_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_4650) (ok := base3_4650_leaf) (chunks := [(List.take 32 base3_4650_U), (List.take 32 (List.drop 32 base3_4650_U)), (List.take 32 (List.drop 64 base3_4650_U)), (List.take 32 (List.drop 96 base3_4650_U))]) base3_4650_ok rfl ?_ base3_4650_leafM_ok ?_ base3_4650_rest
  · rw [base3_4650_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4650_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4650_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4650_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_4650_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4651. A private group that is empty is not listed. -/
def base3_4651 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {1, 5}, {2, 3}, {2, 5}, {3, 4}, {4, 5}, {0, 1, 3, 5}],
   [7, 4, 4, 4, 3, 3, 1, 1, 2, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_4651_nz : NeZero base3_4651.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_4651_U : List (Fin base3_4651.n × Fin base3_4651.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (5 : Fin 14))]

theorem base3_4651_unknowns : base3_4651.unknownList = base3_4651_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_4651_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 4), 1), (.pos (.floor {2, 3} [0, 3, 4, 9]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 11]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 5), 1), (.pos (.pair 2 4 (none : Option (Fin 14))), 1), (.pos (.sees 0 5 [6, 8, 10, 12, 13]), 1),
    (.pos (.sees 4 0 [1, 7, 13]), 1), (.pos (.sees 4 5 [6, 8, 10, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_4651_leafM : List (List ℕ) :=
  [[], [], [537], [2097], [], [], [], [], [13632], [8322], [13632]]

/-- The masks are those of the entries. -/
theorem base3_4651_leafM_ok : base3_4651_leafM = base3_4651_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_4651_plainE : base3_4651.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_4651_inj : Function.Injective base3_4651.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_4651_ok : Leaf.okPart base3_4651 [] base3_4651_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_4651_chunk0 : Leaf.unkPartM base3_4651_leaf base3_4651_leafM (List.take 32 base3_4651_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_4651_chunk1 : Leaf.unkPartM base3_4651_leaf base3_4651_leafM (List.take 32 (List.drop 32 base3_4651_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_4651_chunk2 : Leaf.unkPartM base3_4651_leaf base3_4651_leafM (List.take 32 (List.drop 64 base3_4651_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_4651_chunk3 : Leaf.unkPartM base3_4651_leaf base3_4651_leafM (List.take 32 (List.drop 96 base3_4651_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_4651_rest : Leaf.restPart base3_4651 base3_4651_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_4651_checked : Leaf.check base3_4651 [] base3_4651_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_4651) (ok := base3_4651_leaf) (chunks := [(List.take 32 base3_4651_U), (List.take 32 (List.drop 32 base3_4651_U)), (List.take 32 (List.drop 64 base3_4651_U)), (List.take 32 (List.drop 96 base3_4651_U))]) base3_4651_ok rfl ?_ base3_4651_leafM_ok ?_ base3_4651_rest
  · rw [base3_4651_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4651_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4651_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4651_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_4651_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4652. A private group that is empty is not listed. -/
def base3_4652 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {1, 5}, {2, 4}, {3, 5}, {0, 1, 3, 5}],
   [7, 4, 4, 4, 3, 3, 1, 1, 2, 2, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_4652_nz : NeZero base3_4652.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_4652_U : List (Fin base3_4652.n × Fin base3_4652.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (7 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (8 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (11 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (8 : Fin 12)), ((4 : Fin 12), (9 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (10 : Fin 12)), ((5 : Fin 12), (11 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (2 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (10 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (3 : Fin 12)), ((8 : Fin 12), (4 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (7 : Fin 12)), ((8 : Fin 12), (9 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (4 : Fin 12)), ((9 : Fin 12), (6 : Fin 12)), ((9 : Fin 12), (8 : Fin 12)), ((9 : Fin 12), (10 : Fin 12)), ((9 : Fin 12), (11 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (5 : Fin 12)), ((10 : Fin 12), (7 : Fin 12)), ((10 : Fin 12), (9 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (3 : Fin 12)), ((11 : Fin 12), (5 : Fin 12)), ((11 : Fin 12), (9 : Fin 12))]

theorem base3_4652_unknowns : base3_4652.unknownList = base3_4652_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_4652_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 5), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.floor {0, 4} [0, 1, 5, 7]), 1), (.pos (.impossibleFloor {2, 4} [0, 3, 5, 9]), 2), (.pos (.innerFloor {2, 4} [0, 3, 5, 9]), 1),
    (.pos (.floor {3, 4} [0, 4, 5]), 1), (.pos (.impossibleFloor {0, 2, 4} [0, 1, 3, 5, 7, 9]), 2), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 2), (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 5), 1),
    (.pos (.pair 2 5 (none : Option (Fin 12))), 1), (.pos (.nosilent 0 9 3 5), 1), (.pos (.sees 0 5 [6, 8, 10, 11]), 2),
    (.pos (.sees 5 5 [6, 8, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_4652_leafM : List (List ℕ) :=
  [[], [], [17], [163], [], [553], [49], [], [], [], [], [], [], [], [3392], [3392]]

/-- The masks are those of the entries. -/
theorem base3_4652_leafM_ok : base3_4652_leafM = base3_4652_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_4652_plainE : base3_4652.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_4652_inj : Function.Injective base3_4652.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_4652_ok : Leaf.okPart base3_4652 [] base3_4652_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_4652_chunk0 : Leaf.unkPartM base3_4652_leaf base3_4652_leafM (List.take 32 base3_4652_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_4652_chunk1 : Leaf.unkPartM base3_4652_leaf base3_4652_leafM (List.take 32 (List.drop 32 base3_4652_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_4652_chunk2 : Leaf.unkPartM base3_4652_leaf base3_4652_leafM (List.take 32 (List.drop 64 base3_4652_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_4652_chunk3 : Leaf.unkPartM base3_4652_leaf base3_4652_leafM (List.take 32 (List.drop 96 base3_4652_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_4652_rest : Leaf.restPart base3_4652 base3_4652_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_4652_checked : Leaf.check base3_4652 [] base3_4652_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_4652) (ok := base3_4652_leaf) (chunks := [(List.take 32 base3_4652_U), (List.take 32 (List.drop 32 base3_4652_U)), (List.take 32 (List.drop 64 base3_4652_U)), (List.take 32 (List.drop 96 base3_4652_U))]) base3_4652_ok rfl ?_ base3_4652_leafM_ok ?_ base3_4652_rest
  · rw [base3_4652_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4652_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4652_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4652_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_4652_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4653. A private group that is empty is not listed. -/
def base3_4653 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {1, 5}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {0, 1, 3, 5}],
   [7, 4, 4, 4, 3, 3, 1, 1, 2, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_4653_nz : NeZero base3_4653.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_4653_U : List (Fin base3_4653.n × Fin base3_4653.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base3_4653_unknowns : base3_4653.unknownList = base3_4653_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_4653_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 5), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.floor {0, 4} [0, 1, 5, 7]), 1), (.pos (.floor {2, 4} [0, 3, 5, 9]), 1), (.pos (.floor {3, 4} [0, 4, 5, 11]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 2), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 7 1 5), 1), (.pos (.pair 2 5 (none : Option (Fin 14))), 1), (.pos (.nosilent 0 9 3 5), 1),
    (.pos (.sees 0 5 [6, 8, 10, 12, 13]), 2), (.pos (.sees 5 5 [6, 8, 10, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_4653_leafM : List (List ℕ) :=
  [[], [], [17], [163], [553], [2097], [], [], [], [], [], [], [13632], [13632]]

/-- The masks are those of the entries. -/
theorem base3_4653_leafM_ok : base3_4653_leafM = base3_4653_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_4653_plainE : base3_4653.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_4653_inj : Function.Injective base3_4653.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_4653_ok : Leaf.okPart base3_4653 [] base3_4653_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_4653_chunk0 : Leaf.unkPartM base3_4653_leaf base3_4653_leafM (List.take 32 base3_4653_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_4653_chunk1 : Leaf.unkPartM base3_4653_leaf base3_4653_leafM (List.take 32 (List.drop 32 base3_4653_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_4653_chunk2 : Leaf.unkPartM base3_4653_leaf base3_4653_leafM (List.take 32 (List.drop 64 base3_4653_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_4653_chunk3 : Leaf.unkPartM base3_4653_leaf base3_4653_leafM (List.take 32 (List.drop 96 base3_4653_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_4653_rest : Leaf.restPart base3_4653 base3_4653_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_4653_checked : Leaf.check base3_4653 [] base3_4653_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_4653) (ok := base3_4653_leaf) (chunks := [(List.take 32 base3_4653_U), (List.take 32 (List.drop 32 base3_4653_U)), (List.take 32 (List.drop 64 base3_4653_U)), (List.take 32 (List.drop 96 base3_4653_U))]) base3_4653_ok rfl ?_ base3_4653_leafM_ok ?_ base3_4653_rest
  · rw [base3_4653_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4653_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4653_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4653_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_4653_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4654. A private group that is empty is not listed. -/
def base3_4654 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {1, 5}, {2, 5}, {3, 4}, {0, 1, 3, 5}],
   [7, 4, 4, 4, 3, 3, 1, 1, 2, 2, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_4654_nz : NeZero base3_4654.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_4654_U : List (Fin base3_4654.n × Fin base3_4654.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (7 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (8 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (11 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (8 : Fin 12)), ((4 : Fin 12), (9 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (9 : Fin 12)), ((5 : Fin 12), (11 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (10 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (2 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (9 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (3 : Fin 12)), ((8 : Fin 12), (4 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (7 : Fin 12)), ((8 : Fin 12), (10 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (4 : Fin 12)), ((9 : Fin 12), (5 : Fin 12)), ((9 : Fin 12), (7 : Fin 12)), ((9 : Fin 12), (10 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (6 : Fin 12)), ((10 : Fin 12), (8 : Fin 12)), ((10 : Fin 12), (9 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (3 : Fin 12)), ((11 : Fin 12), (5 : Fin 12))]

theorem base3_4654_unknowns : base3_4654.unknownList = base3_4654_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_4654_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 5), 1), (.pos (.floor {0, 4} [0, 1, 5, 7]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 10]), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.pair 2 5 (none : Option (Fin 12))), 1), (.pos (.pair 3 5 (none : Option (Fin 12))), 1), (.pos (.sees 0 5 [6, 8, 9, 11]), 1),
    (.pos (.sees 5 5 [6, 8, 9, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_4654_leafM : List (List ℕ) :=
  [[], [], [163], [1073], [], [], [], [], [2880], [2880]]

/-- The masks are those of the entries. -/
theorem base3_4654_leafM_ok : base3_4654_leafM = base3_4654_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_4654_plainE : base3_4654.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_4654_inj : Function.Injective base3_4654.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_4654_ok : Leaf.okPart base3_4654 [] base3_4654_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_4654_chunk0 : Leaf.unkPartM base3_4654_leaf base3_4654_leafM (List.take 32 base3_4654_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_4654_chunk1 : Leaf.unkPartM base3_4654_leaf base3_4654_leafM (List.take 32 (List.drop 32 base3_4654_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_4654_chunk2 : Leaf.unkPartM base3_4654_leaf base3_4654_leafM (List.take 32 (List.drop 64 base3_4654_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_4654_chunk3 : Leaf.unkPartM base3_4654_leaf base3_4654_leafM (List.take 32 (List.drop 96 base3_4654_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_4654_rest : Leaf.restPart base3_4654 base3_4654_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_4654_checked : Leaf.check base3_4654 [] base3_4654_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_4654) (ok := base3_4654_leaf) (chunks := [(List.take 32 base3_4654_U), (List.take 32 (List.drop 32 base3_4654_U)), (List.take 32 (List.drop 64 base3_4654_U)), (List.take 32 (List.drop 96 base3_4654_U))]) base3_4654_ok rfl ?_ base3_4654_leafM_ok ?_ base3_4654_rest
  · rw [base3_4654_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4654_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4654_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4654_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_4654_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4655. A private group that is empty is not listed. -/
def base3_4655 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {1, 5}, {2, 3}, {2, 5}, {4, 5}, {0, 1, 3, 5}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 2, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_4655_nz : NeZero base3_4655.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_4655_U : List (Fin base3_4655.n × Fin base3_4655.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (5 : Fin 13))]

theorem base3_4655_unknowns : base3_4655.unknownList = base3_4655_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_4655_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.impossibleFloor {2, 3} [0, 3, 4, 9]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 5), 1), (.pos (.nosilent 0 9 3 4), 1),
    (.pos (.sees 0 5 [6, 8, 10, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_4655_leafM : List (List ℕ) :=
  [[], [17], [33], [], [], [], [], [], [], [7488]]

/-- The masks are those of the entries. -/
theorem base3_4655_leafM_ok : base3_4655_leafM = base3_4655_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_4655_plainE : base3_4655.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_4655_inj : Function.Injective base3_4655.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_4655_ok : Leaf.okPart base3_4655 [] base3_4655_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_4655_chunk0 : Leaf.unkPartM base3_4655_leaf base3_4655_leafM (List.take 32 base3_4655_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_4655_chunk1 : Leaf.unkPartM base3_4655_leaf base3_4655_leafM (List.take 32 (List.drop 32 base3_4655_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_4655_chunk2 : Leaf.unkPartM base3_4655_leaf base3_4655_leafM (List.take 32 (List.drop 64 base3_4655_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_4655_chunk3 : Leaf.unkPartM base3_4655_leaf base3_4655_leafM (List.take 32 (List.drop 96 base3_4655_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_4655_rest : Leaf.restPart base3_4655 base3_4655_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_4655_checked : Leaf.check base3_4655 [] base3_4655_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_4655) (ok := base3_4655_leaf) (chunks := [(List.take 32 base3_4655_U), (List.take 32 (List.drop 32 base3_4655_U)), (List.take 32 (List.drop 64 base3_4655_U)), (List.take 32 (List.drop 96 base3_4655_U))]) base3_4655_ok rfl ?_ base3_4655_leafM_ok ?_ base3_4655_rest
  · rw [base3_4655_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4655_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4655_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4655_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_4655_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4656. A private group that is empty is not listed. -/
def base3_4656 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {1, 5}, {2, 3}, {3, 5}, {4, 5}, {0, 1, 3, 5}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 2, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_4656_nz : NeZero base3_4656.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_4656_U : List (Fin base3_4656.n × Fin base3_4656.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (5 : Fin 13))]

theorem base3_4656_unknowns : base3_4656.unknownList = base3_4656_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_4656_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.impossibleFloor {2, 3} [0, 3, 4, 9]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 5), 1), (.pos (.nosilent 0 9 3 4), 1),
    (.pos (.sees 0 5 [6, 8, 10, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_4656_leafM : List (List ℕ) :=
  [[], [17], [33], [], [], [], [], [], [], [7488]]

/-- The masks are those of the entries. -/
theorem base3_4656_leafM_ok : base3_4656_leafM = base3_4656_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_4656_plainE : base3_4656.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_4656_inj : Function.Injective base3_4656.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_4656_ok : Leaf.okPart base3_4656 [] base3_4656_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_4656_chunk0 : Leaf.unkPartM base3_4656_leaf base3_4656_leafM (List.take 32 base3_4656_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_4656_chunk1 : Leaf.unkPartM base3_4656_leaf base3_4656_leafM (List.take 32 (List.drop 32 base3_4656_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_4656_chunk2 : Leaf.unkPartM base3_4656_leaf base3_4656_leafM (List.take 32 (List.drop 64 base3_4656_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_4656_chunk3 : Leaf.unkPartM base3_4656_leaf base3_4656_leafM (List.take 32 (List.drop 96 base3_4656_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_4656_rest : Leaf.restPart base3_4656 base3_4656_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_4656_checked : Leaf.check base3_4656 [] base3_4656_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_4656) (ok := base3_4656_leaf) (chunks := [(List.take 32 base3_4656_U), (List.take 32 (List.drop 32 base3_4656_U)), (List.take 32 (List.drop 64 base3_4656_U)), (List.take 32 (List.drop 96 base3_4656_U))]) base3_4656_ok rfl ?_ base3_4656_leafM_ok ?_ base3_4656_rest
  · rw [base3_4656_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4656_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4656_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4656_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_4656_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4657. A private group that is empty is not listed. -/
def base3_4657 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {1, 5}, {2, 3}, {4, 5}, {0, 1, 3, 5}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 2, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_4657_nz : NeZero base3_4657.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_4657_U : List (Fin base3_4657.n × Fin base3_4657.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (7 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (8 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (11 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (8 : Fin 12)), ((4 : Fin 12), (10 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (9 : Fin 12)), ((5 : Fin 12), (11 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (2 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (9 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (3 : Fin 12)), ((8 : Fin 12), (4 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (7 : Fin 12)), ((8 : Fin 12), (9 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (5 : Fin 12)), ((9 : Fin 12), (6 : Fin 12)), ((9 : Fin 12), (7 : Fin 12)), ((9 : Fin 12), (8 : Fin 12)), ((9 : Fin 12), (10 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (4 : Fin 12)), ((10 : Fin 12), (9 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (3 : Fin 12)), ((11 : Fin 12), (5 : Fin 12))]

theorem base3_4657_unknowns : base3_4657.unknownList = base3_4657_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_4657_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.impossibleFloor {2, 3} [0, 3, 4, 9]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 5), 1), (.pos (.nosilent 0 9 3 4), 1),
    (.pos (.sees 0 5 [6, 8, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_4657_leafM : List (List ℕ) :=
  [[], [17], [33], [], [], [], [], [], [], [3392]]

/-- The masks are those of the entries. -/
theorem base3_4657_leafM_ok : base3_4657_leafM = base3_4657_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_4657_plainE : base3_4657.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_4657_inj : Function.Injective base3_4657.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_4657_ok : Leaf.okPart base3_4657 [] base3_4657_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_4657_chunk0 : Leaf.unkPartM base3_4657_leaf base3_4657_leafM (List.take 32 base3_4657_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_4657_chunk1 : Leaf.unkPartM base3_4657_leaf base3_4657_leafM (List.take 32 (List.drop 32 base3_4657_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_4657_chunk2 : Leaf.unkPartM base3_4657_leaf base3_4657_leafM (List.take 32 (List.drop 64 base3_4657_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_4657_chunk3 : Leaf.unkPartM base3_4657_leaf base3_4657_leafM (List.take 32 (List.drop 96 base3_4657_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_4657_rest : Leaf.restPart base3_4657 base3_4657_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_4657_checked : Leaf.check base3_4657 [] base3_4657_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_4657) (ok := base3_4657_leaf) (chunks := [(List.take 32 base3_4657_U), (List.take 32 (List.drop 32 base3_4657_U)), (List.take 32 (List.drop 64 base3_4657_U)), (List.take 32 (List.drop 96 base3_4657_U))]) base3_4657_ok rfl ?_ base3_4657_leafM_ok ?_ base3_4657_rest
  · rw [base3_4657_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4657_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4657_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4657_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_4657_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4658. A private group that is empty is not listed. -/
def base3_4658 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {1, 5}, {2, 3}, {2, 4}, {2, 5}, {3, 5}, {4, 5}, {0, 1, 3, 5}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_4658_nz : NeZero base3_4658.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_4658_U : List (Fin base3_4658.n × Fin base3_4658.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (8 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (14 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (8 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (1 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (7 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((10 : Fin 15), (14 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (5 : Fin 15)), ((14 : Fin 15), (10 : Fin 15))]

theorem base3_4658_unknowns : base3_4658.unknownList = base3_4658_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_4658_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 3), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.floor {0, 2} [0, 1, 3]), 1), (.pos (.floor {2, 3} [0, 3, 4, 9]), 1), (.pos (.floor {2, 4} [0, 3, 5, 10]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 2), (.pos (.contact 0 4), 1),
    (.pos (.nosilent 0 7 1 5), 2), (.pos (.pair 2 3 (none : Option (Fin 15))), 1), (.pos (.nosilent 0 9 3 4), 1),
    (.pos (.nosilent 0 10 3 5), 1), (.pos (.sees 0 5 [6, 8, 11, 12, 13, 14]), 2), (.pos (.sees 3 5 [6, 8, 11, 12, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_4658_leafM : List (List ℕ) :=
  [[], [], [33], [11], [537], [1065], [], [], [], [], [], [], [], [31040], [31040]]

/-- The masks are those of the entries. -/
theorem base3_4658_leafM_ok : base3_4658_leafM = base3_4658_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_4658_plainE : base3_4658.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_4658_inj : Function.Injective base3_4658.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_4658_ok : Leaf.okPart base3_4658 [] base3_4658_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_4658_chunk0 : Leaf.unkPartM base3_4658_leaf base3_4658_leafM (List.take 32 base3_4658_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_4658_chunk1 : Leaf.unkPartM base3_4658_leaf base3_4658_leafM (List.take 32 (List.drop 32 base3_4658_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_4658_chunk2 : Leaf.unkPartM base3_4658_leaf base3_4658_leafM (List.take 32 (List.drop 64 base3_4658_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_4658_chunk3 : Leaf.unkPartM base3_4658_leaf base3_4658_leafM (List.take 32 (List.drop 96 base3_4658_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_4658_chunk4 : Leaf.unkPartM base3_4658_leaf base3_4658_leafM (List.take 32 (List.drop 128 base3_4658_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_4658_rest : Leaf.restPart base3_4658 base3_4658_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_4658_checked : Leaf.check base3_4658 [] base3_4658_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_4658) (ok := base3_4658_leaf) (chunks := [(List.take 32 base3_4658_U), (List.take 32 (List.drop 32 base3_4658_U)), (List.take 32 (List.drop 64 base3_4658_U)), (List.take 32 (List.drop 96 base3_4658_U)), (List.take 32 (List.drop 128 base3_4658_U))]) base3_4658_ok rfl ?_ base3_4658_leafM_ok ?_ base3_4658_rest
  · rw [base3_4658_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4658_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4658_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4658_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4658_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_4658_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4659. A private group that is empty is not listed. -/
def base3_4659 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {1, 5}, {2, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 1, 3, 5}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_4659_nz : NeZero base3_4659.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_4659_U : List (Fin base3_4659.n × Fin base3_4659.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (10 : Fin 14))]

theorem base3_4659_unknowns : base3_4659.unknownList = base3_4659_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_4659_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 3), 1), (.pos (.cap 5), 1),
    (.pos (.floor {0, 2} [0, 1, 3]), 1), (.pos (.floor {0, 4} [0, 1, 5, 7]), 1), (.pos (.floor {1, 2} [0, 2, 3]), 1),
    (.pos (.floor {1, 4} [0, 2, 5]), 1), (.pos (.floor {2, 3} [0, 3, 4, 9]), 1), (.pos (.floor {2, 4} [0, 3, 5, 10]), 2),
    (.pos (.floor {3, 4} [0, 4, 5]), 1), (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 2),
    (.pos (.contact 0 4), 2), (.pos (.nosilent 0 7 1 5), 3), (.pos (.nosilent 0 9 3 4), 3),
    (.pos (.nosilent 0 10 3 5), 2), (.pos (.sees 0 5 [6, 8, 11, 12, 13]), 4), (.pos (.sees 3 5 [6, 8, 11, 12, 13]), 1),
    (.pos (.sees 5 5 [6, 8, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_4659_leafM : List (List ℕ) :=
  [[], [], [], [11], [163], [13], [37], [537], [1065], [49], [], [], [], [], [], [], [14656], [14656], [14656]]

/-- The masks are those of the entries. -/
theorem base3_4659_leafM_ok : base3_4659_leafM = base3_4659_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_4659_plainE : base3_4659.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_4659_inj : Function.Injective base3_4659.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_4659_ok : Leaf.okPart base3_4659 [] base3_4659_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_4659_chunk0 : Leaf.unkPartM base3_4659_leaf base3_4659_leafM (List.take 32 base3_4659_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_4659_chunk1 : Leaf.unkPartM base3_4659_leaf base3_4659_leafM (List.take 32 (List.drop 32 base3_4659_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_4659_chunk2 : Leaf.unkPartM base3_4659_leaf base3_4659_leafM (List.take 32 (List.drop 64 base3_4659_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_4659_chunk3 : Leaf.unkPartM base3_4659_leaf base3_4659_leafM (List.take 32 (List.drop 96 base3_4659_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_4659_rest : Leaf.restPart base3_4659 base3_4659_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_4659_checked : Leaf.check base3_4659 [] base3_4659_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_4659) (ok := base3_4659_leaf) (chunks := [(List.take 32 base3_4659_U), (List.take 32 (List.drop 32 base3_4659_U)), (List.take 32 (List.drop 64 base3_4659_U)), (List.take 32 (List.drop 96 base3_4659_U))]) base3_4659_ok rfl ?_ base3_4659_leafM_ok ?_ base3_4659_rest
  · rw [base3_4659_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4659_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4659_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4659_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_4659_chunk3

end Erdos151
