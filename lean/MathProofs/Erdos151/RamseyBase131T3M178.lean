import MathProofs.Erdos151.RamseyClassFast

/-! Representatives 3560 to 3579 of the count triple (7, 19, 37) at 131 edges.
Every representative is a configuration with one leaf whose certificate the kernel
checks in parts: the entries, the unknowns in chunks (by the values of their positions and
the bit masks of their lists), and the remaining conditions. The unknowns are listed once;
the chunks are cuts of that list. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
representative 3560. A private group that is empty is not listed. -/
def base3_3560 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 2}, {1, 3}, {3, 5}, {4, 5}, {2, 3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_3560_nz : NeZero base3_3560.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_3560_U : List (Fin base3_3560.n × Fin base3_3560.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13))]

theorem base3_3560_unknowns : base3_3560.unknownList = base3_3560_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_3560_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 3), 2), (.pos (.cap 4), 1),
    (.pos (.cap 5), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 4),
    (.pos (.floor {1, 2} [0, 2, 3, 8]), 1), (.pos (.floor {2, 4} [0, 3, 5]), 1), (.pos (.floor {3, 4} [0, 4, 5]), 1),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 4), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7]), 1), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 7]), 1),
    (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 9]), 1), (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 10, 11, 12]), 1), (.pos (.contact 0 1), 2),
    (.pos (.contact 0 2), 2), (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 3), 2),
    (.pos (.nosilent 0 8 2 3), 2), (.pos (.nosilent 0 9 2 4), 3), (.pos (.sees 0 5 [6, 10, 11, 12]), 3),
    (.pos (.sees 3 5 [6, 10, 11, 12]), 1), (.pos (.sees 5 1 [2, 8, 9]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_3560_leafM : List (List ℕ) :=
  [[], [], [], [], [17], [], [269], [41], [49], [], [155], [171], [797], [7289], [], [], [], [], [], [], [7232], [7232], [772]]

/-- The masks are those of the entries. -/
theorem base3_3560_leafM_ok : base3_3560_leafM = base3_3560_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_3560_plainE : base3_3560.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_3560_inj : Function.Injective base3_3560.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_3560_ok : Leaf.okPart base3_3560 [] base3_3560_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_3560_chunk0 : Leaf.unkPartM base3_3560_leaf base3_3560_leafM (List.take 32 base3_3560_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_3560_chunk1 : Leaf.unkPartM base3_3560_leaf base3_3560_leafM (List.take 32 (List.drop 32 base3_3560_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_3560_chunk2 : Leaf.unkPartM base3_3560_leaf base3_3560_leafM (List.take 32 (List.drop 64 base3_3560_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_3560_chunk3 : Leaf.unkPartM base3_3560_leaf base3_3560_leafM (List.take 32 (List.drop 96 base3_3560_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_3560_rest : Leaf.restPart base3_3560 base3_3560_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_3560_checked : Leaf.check base3_3560 [] base3_3560_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_3560) (ok := base3_3560_leaf) (chunks := [(List.take 32 base3_3560_U), (List.take 32 (List.drop 32 base3_3560_U)), (List.take 32 (List.drop 64 base3_3560_U)), (List.take 32 (List.drop 96 base3_3560_U))]) base3_3560_ok rfl ?_ base3_3560_leafM_ok ?_ base3_3560_rest
  · rw [base3_3560_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3560_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3560_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3560_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_3560_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 3561. A private group that is empty is not listed. -/
def base3_3561 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 2}, {1, 5}, {3, 4}, {3, 5}, {4, 5}, {2, 3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_3561_nz : NeZero base3_3561.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_3561_U : List (Fin base3_3561.n × Fin base3_3561.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14))]

theorem base3_3561_unknowns : base3_3561.unknownList = base3_3561_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_3561_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 3), 1), (.pos (.floor {4} [0, 5]), 2),
    (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 3), (.pos (.innerFloor {0, 2} [0, 1, 3, 7]), 1), (.pos (.floor {1, 2} [0, 2, 3, 8]), 1),
    (.pos (.floor {2, 3} [0, 3, 4]), 1), (.pos (.floor {2, 4} [0, 3, 5]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 3),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 2), (.pos (.contact 0 4), 2),
    (.pos (.nosilent 0 7 1 3), 2), (.pos (.nosilent 0 8 2 3), 2), (.pos (.sees 0 5 [6, 9, 11, 12, 13]), 3),
    (.pos (.sees 3 5 [6, 9, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_3561_leafM : List (List ℕ) :=
  [[], [], [33], [], [139], [269], [25], [41], [], [], [], [], [], [], [14912], [14912]]

/-- The masks are those of the entries. -/
theorem base3_3561_leafM_ok : base3_3561_leafM = base3_3561_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_3561_plainE : base3_3561.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_3561_inj : Function.Injective base3_3561.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_3561_ok : Leaf.okPart base3_3561 [] base3_3561_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_3561_chunk0 : Leaf.unkPartM base3_3561_leaf base3_3561_leafM (List.take 32 base3_3561_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_3561_chunk1 : Leaf.unkPartM base3_3561_leaf base3_3561_leafM (List.take 32 (List.drop 32 base3_3561_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_3561_chunk2 : Leaf.unkPartM base3_3561_leaf base3_3561_leafM (List.take 32 (List.drop 64 base3_3561_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_3561_chunk3 : Leaf.unkPartM base3_3561_leaf base3_3561_leafM (List.take 32 (List.drop 96 base3_3561_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_3561_rest : Leaf.restPart base3_3561 base3_3561_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_3561_checked : Leaf.check base3_3561 [] base3_3561_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_3561) (ok := base3_3561_leaf) (chunks := [(List.take 32 base3_3561_U), (List.take 32 (List.drop 32 base3_3561_U)), (List.take 32 (List.drop 64 base3_3561_U)), (List.take 32 (List.drop 96 base3_3561_U))]) base3_3561_ok rfl ?_ base3_3561_leafM_ok ?_ base3_3561_rest
  · rw [base3_3561_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3561_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3561_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3561_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_3561_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 3562. A private group that is empty is not listed. -/
def base3_3562 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {2, 5}, {4, 5}, {2, 3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 2, 2, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_3562_nz : NeZero base3_3562.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_3562_U : List (Fin base3_3562.n × Fin base3_3562.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((1 : Fin 12), (11 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (7 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((2 : Fin 12), (11 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (8 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (9 : Fin 12)), ((4 : Fin 12), (10 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (9 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (2 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (10 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (3 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (6 : Fin 12)), ((8 : Fin 12), (7 : Fin 12)), ((8 : Fin 12), (9 : Fin 12)), ((8 : Fin 12), (10 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (4 : Fin 12)), ((9 : Fin 12), (5 : Fin 12)), ((9 : Fin 12), (8 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (4 : Fin 12)), ((10 : Fin 12), (7 : Fin 12)), ((10 : Fin 12), (8 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (1 : Fin 12)), ((11 : Fin 12), (2 : Fin 12))]

theorem base3_3562_unknowns : base3_3562.unknownList = base3_3562_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_3562_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 1), (.pos (.impossibleFloor {1, 3} [0, 2, 4, 8]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1),
    (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 8]), 1), (.pos (.contact 0 5), 1), (.pos (.pair 1 5 (none : Option (Fin 12))), 1),
    (.pos (.pair 2 5 (none : Option (Fin 12))), 1), (.pos (.sees 0 5 [6, 9, 10, 11]), 1), (.pos (.sees 1 5 [6, 9, 10, 11]), 1),
    (.pos (.sees 2 5 [6, 9, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_3562_leafM : List (List ℕ) :=
  [[], [], [], [], [], [143], [279], [], [], [], [3648], [3648], [3648]]

/-- The masks are those of the entries. -/
theorem base3_3562_leafM_ok : base3_3562_leafM = base3_3562_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_3562_plainE : base3_3562.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_3562_inj : Function.Injective base3_3562.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_3562_ok : Leaf.okPart base3_3562 [] base3_3562_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_3562_chunk0 : Leaf.unkPartM base3_3562_leaf base3_3562_leafM (List.take 32 base3_3562_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_3562_chunk1 : Leaf.unkPartM base3_3562_leaf base3_3562_leafM (List.take 32 (List.drop 32 base3_3562_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_3562_chunk2 : Leaf.unkPartM base3_3562_leaf base3_3562_leafM (List.take 32 (List.drop 64 base3_3562_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_3562_chunk3 : Leaf.unkPartM base3_3562_leaf base3_3562_leafM (List.take 32 (List.drop 96 base3_3562_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_3562_rest : Leaf.restPart base3_3562 base3_3562_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_3562_checked : Leaf.check base3_3562 [] base3_3562_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_3562) (ok := base3_3562_leaf) (chunks := [(List.take 32 base3_3562_U), (List.take 32 (List.drop 32 base3_3562_U)), (List.take 32 (List.drop 64 base3_3562_U)), (List.take 32 (List.drop 96 base3_3562_U))]) base3_3562_ok rfl ?_ base3_3562_leafM_ok ?_ base3_3562_rest
  · rw [base3_3562_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3562_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3562_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3562_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_3562_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 3563. A private group that is empty is not listed. -/
def base3_3563 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {4, 5}, {2, 3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 2, 2, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_3563_nz : NeZero base3_3563.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_3563_U : List (Fin base3_3563.n × Fin base3_3563.n) :=
  [((0 : Fin 11), (0 : Fin 11)), ((0 : Fin 11), (1 : Fin 11)), ((0 : Fin 11), (2 : Fin 11)), ((0 : Fin 11), (3 : Fin 11)), ((0 : Fin 11), (4 : Fin 11)), ((0 : Fin 11), (5 : Fin 11)), ((0 : Fin 11), (6 : Fin 11)), ((0 : Fin 11), (7 : Fin 11)), ((0 : Fin 11), (8 : Fin 11)), ((0 : Fin 11), (9 : Fin 11)), ((0 : Fin 11), (10 : Fin 11)), ((1 : Fin 11), (0 : Fin 11)), ((1 : Fin 11), (2 : Fin 11)), ((1 : Fin 11), (3 : Fin 11)), ((1 : Fin 11), (4 : Fin 11)), ((1 : Fin 11), (5 : Fin 11)), ((1 : Fin 11), (6 : Fin 11)), ((1 : Fin 11), (8 : Fin 11)), ((1 : Fin 11), (9 : Fin 11)), ((1 : Fin 11), (10 : Fin 11)), ((2 : Fin 11), (0 : Fin 11)), ((2 : Fin 11), (1 : Fin 11)), ((2 : Fin 11), (3 : Fin 11)), ((2 : Fin 11), (4 : Fin 11)), ((2 : Fin 11), (5 : Fin 11)), ((2 : Fin 11), (6 : Fin 11)), ((2 : Fin 11), (7 : Fin 11)), ((2 : Fin 11), (9 : Fin 11)), ((2 : Fin 11), (10 : Fin 11)), ((3 : Fin 11), (0 : Fin 11)), ((3 : Fin 11), (1 : Fin 11)), ((3 : Fin 11), (2 : Fin 11)), ((3 : Fin 11), (4 : Fin 11)), ((3 : Fin 11), (5 : Fin 11)), ((3 : Fin 11), (6 : Fin 11)), ((3 : Fin 11), (8 : Fin 11)), ((3 : Fin 11), (9 : Fin 11)), ((4 : Fin 11), (0 : Fin 11)), ((4 : Fin 11), (1 : Fin 11)), ((4 : Fin 11), (2 : Fin 11)), ((4 : Fin 11), (3 : Fin 11)), ((4 : Fin 11), (5 : Fin 11)), ((4 : Fin 11), (6 : Fin 11)), ((4 : Fin 11), (7 : Fin 11)), ((4 : Fin 11), (9 : Fin 11)), ((5 : Fin 11), (0 : Fin 11)), ((5 : Fin 11), (1 : Fin 11)), ((5 : Fin 11), (2 : Fin 11)), ((5 : Fin 11), (3 : Fin 11)), ((5 : Fin 11), (4 : Fin 11)), ((5 : Fin 11), (6 : Fin 11)), ((5 : Fin 11), (7 : Fin 11)), ((5 : Fin 11), (8 : Fin 11)), ((6 : Fin 11), (0 : Fin 11)), ((6 : Fin 11), (1 : Fin 11)), ((6 : Fin 11), (2 : Fin 11)), ((6 : Fin 11), (3 : Fin 11)), ((6 : Fin 11), (4 : Fin 11)), ((6 : Fin 11), (5 : Fin 11)), ((6 : Fin 11), (7 : Fin 11)), ((6 : Fin 11), (8 : Fin 11)), ((7 : Fin 11), (0 : Fin 11)), ((7 : Fin 11), (2 : Fin 11)), ((7 : Fin 11), (4 : Fin 11)), ((7 : Fin 11), (5 : Fin 11)), ((7 : Fin 11), (6 : Fin 11)), ((7 : Fin 11), (8 : Fin 11)), ((7 : Fin 11), (9 : Fin 11)), ((8 : Fin 11), (0 : Fin 11)), ((8 : Fin 11), (1 : Fin 11)), ((8 : Fin 11), (3 : Fin 11)), ((8 : Fin 11), (5 : Fin 11)), ((8 : Fin 11), (6 : Fin 11)), ((8 : Fin 11), (7 : Fin 11)), ((8 : Fin 11), (9 : Fin 11)), ((9 : Fin 11), (0 : Fin 11)), ((9 : Fin 11), (1 : Fin 11)), ((9 : Fin 11), (2 : Fin 11)), ((9 : Fin 11), (3 : Fin 11)), ((9 : Fin 11), (4 : Fin 11)), ((9 : Fin 11), (7 : Fin 11)), ((9 : Fin 11), (8 : Fin 11)), ((10 : Fin 11), (0 : Fin 11)), ((10 : Fin 11), (1 : Fin 11)), ((10 : Fin 11), (2 : Fin 11))]

theorem base3_3563_unknowns : base3_3563.unknownList = base3_3563_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_3563_leaf : List (Row 11 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.paircap 5 6), 2), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 2), (.pos (.impossibleFloor {1, 3} [0, 2, 4, 8]), 2),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 8]), 1), (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 9]), 1),
    (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 9]), 1), (.pos (.contact 0 3), 1), (.pos (.contact 0 4), 1),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.nosilent 0 8 2 4), 1), (.pos (.sees 10 0 [1, 7]), 1),
    (.pos (.sees 10 1 [2, 8]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_3563_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [143], [279], [611], [613], [], [], [], [], [130], [260]]

/-- The masks are those of the entries. -/
theorem base3_3563_leafM_ok : base3_3563_leafM = base3_3563_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_3563_plainE : base3_3563.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_3563_inj : Function.Injective base3_3563.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_3563_ok : Leaf.okPart base3_3563 [] base3_3563_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_3563_chunk0 : Leaf.unkPartM base3_3563_leaf base3_3563_leafM (List.take 32 base3_3563_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_3563_chunk1 : Leaf.unkPartM base3_3563_leaf base3_3563_leafM (List.take 32 (List.drop 32 base3_3563_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_3563_chunk2 : Leaf.unkPartM base3_3563_leaf base3_3563_leafM (List.take 32 (List.drop 64 base3_3563_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_3563_rest : Leaf.restPart base3_3563 base3_3563_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_3563_checked : Leaf.check base3_3563 [] base3_3563_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_3563) (ok := base3_3563_leaf) (chunks := [(List.take 32 base3_3563_U), (List.take 32 (List.drop 32 base3_3563_U)), (List.take 32 (List.drop 64 base3_3563_U))]) base3_3563_ok rfl ?_ base3_3563_leafM_ok ?_ base3_3563_rest
  · rw [base3_3563_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3563_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3563_chunk1
    rcases List.mem_singleton.mp hc with rfl
    exact base3_3563_chunk2

/-- The labels, the sizes of their classes and the ordered edge total of
representative 3564. A private group that is empty is not listed. -/
def base3_3564 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {1, 4}, {1, 5}, {3, 5}, {4, 5}, {2, 3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_3564_nz : NeZero base3_3564.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_3564_U : List (Fin base3_3564.n × Fin base3_3564.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14))]

theorem base3_3564_unknowns : base3_3564.unknownList = base3_3564_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_3564_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 2), 2), (.pos (.cap 3), 2),
    (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 4), (.pos (.floor {1, 3} [0, 2, 4, 8]), 2), (.pos (.floor {1, 4} [0, 2, 5, 9]), 2),
    (.pos (.floor {2, 3} [0, 3, 4]), 1), (.pos (.floor {2, 4} [0, 3, 5]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 2),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 3), 2), (.pos (.contact 0 4), 1),
    (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 3), 2), (.pos (.pair 2 3 (none : Option (Fin 14))), 1),
    (.pos (.nosilent 0 8 2 4), 2), (.pos (.nosilent 0 9 2 5), 2), (.pos (.pair 3 6 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 5 [6, 10, 11, 12, 13]), 4), (.pos (.sees 2 5 [6, 10, 11, 12, 13]), 2), (.pos (.sees 3 1 [2, 8, 9, 10]), 1),
    (.pos (.sees 3 3 [4, 8, 11, 13]), 1), (.pos (.sees 3 4 [5, 9, 12, 13]), 1), (.pos (.sees 3 5 [6, 10, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_3564_leafM : List (List ℕ) :=
  [[], [], [], [], [277], [549], [25], [41], [143], [], [], [], [], [], [], [], [], [], [15424], [15424], [1796], [10512], [12832], [15424]]

/-- The masks are those of the entries. -/
theorem base3_3564_leafM_ok : base3_3564_leafM = base3_3564_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_3564_plainE : base3_3564.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_3564_inj : Function.Injective base3_3564.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_3564_ok : Leaf.okPart base3_3564 [] base3_3564_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_3564_chunk0 : Leaf.unkPartM base3_3564_leaf base3_3564_leafM (List.take 32 base3_3564_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_3564_chunk1 : Leaf.unkPartM base3_3564_leaf base3_3564_leafM (List.take 32 (List.drop 32 base3_3564_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_3564_chunk2 : Leaf.unkPartM base3_3564_leaf base3_3564_leafM (List.take 32 (List.drop 64 base3_3564_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_3564_chunk3 : Leaf.unkPartM base3_3564_leaf base3_3564_leafM (List.take 32 (List.drop 96 base3_3564_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_3564_rest : Leaf.restPart base3_3564 base3_3564_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_3564_checked : Leaf.check base3_3564 [] base3_3564_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_3564) (ok := base3_3564_leaf) (chunks := [(List.take 32 base3_3564_U), (List.take 32 (List.drop 32 base3_3564_U)), (List.take 32 (List.drop 64 base3_3564_U)), (List.take 32 (List.drop 96 base3_3564_U))]) base3_3564_ok rfl ?_ base3_3564_leafM_ok ?_ base3_3564_rest
  · rw [base3_3564_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3564_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3564_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3564_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_3564_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 3565. A private group that is empty is not listed. -/
def base3_3565 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {1, 4}, {2, 5}, {3, 5}, {4, 5}, {2, 3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_3565_nz : NeZero base3_3565.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_3565_U : List (Fin base3_3565.n × Fin base3_3565.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14))]

theorem base3_3565_unknowns : base3_3565.unknownList = base3_3565_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_3565_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 5), (.pos (.cap 2), 2), (.pos (.cap 3), 2),
    (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 5), (.pos (.floor {1, 3} [0, 2, 4, 8]), 2), (.pos (.floor {1, 4} [0, 2, 5, 9]), 2),
    (.pos (.floor {2, 3} [0, 3, 4]), 2), (.pos (.floor {2, 4} [0, 3, 5]), 2), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 2),
    (.pos (.contact 0 1), 3), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.contact 0 4), 1), (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 3), 3),
    (.pos (.nosilent 0 8 2 4), 3), (.pos (.nosilent 0 9 2 5), 3), (.pos (.sees 0 5 [6, 10, 11, 12, 13]), 5),
    (.pos (.sees 2 5 [6, 10, 11, 12, 13]), 2), (.pos (.sees 3 1 [2, 8, 9]), 2), (.pos (.sees 3 5 [6, 10, 11, 12, 13]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_3565_leafM : List (List ℕ) :=
  [[], [], [], [], [277], [549], [25], [41], [143], [], [], [], [], [], [], [], [], [15424], [15424], [772], [15424]]

/-- The masks are those of the entries. -/
theorem base3_3565_leafM_ok : base3_3565_leafM = base3_3565_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_3565_plainE : base3_3565.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_3565_inj : Function.Injective base3_3565.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_3565_ok : Leaf.okPart base3_3565 [] base3_3565_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_3565_chunk0 : Leaf.unkPartM base3_3565_leaf base3_3565_leafM (List.take 32 base3_3565_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_3565_chunk1 : Leaf.unkPartM base3_3565_leaf base3_3565_leafM (List.take 32 (List.drop 32 base3_3565_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_3565_chunk2 : Leaf.unkPartM base3_3565_leaf base3_3565_leafM (List.take 32 (List.drop 64 base3_3565_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_3565_chunk3 : Leaf.unkPartM base3_3565_leaf base3_3565_leafM (List.take 32 (List.drop 96 base3_3565_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_3565_rest : Leaf.restPart base3_3565 base3_3565_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_3565_checked : Leaf.check base3_3565 [] base3_3565_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_3565) (ok := base3_3565_leaf) (chunks := [(List.take 32 base3_3565_U), (List.take 32 (List.drop 32 base3_3565_U)), (List.take 32 (List.drop 64 base3_3565_U)), (List.take 32 (List.drop 96 base3_3565_U))]) base3_3565_ok rfl ?_ base3_3565_leafM_ok ?_ base3_3565_rest
  · rw [base3_3565_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3565_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3565_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3565_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_3565_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 3566. A private group that is empty is not listed. -/
def base3_3566 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {1, 4}, {3, 5}, {4, 5}, {2, 3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 2, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_3566_nz : NeZero base3_3566.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_3566_U : List (Fin base3_3566.n × Fin base3_3566.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13))]

theorem base3_3566_unknowns : base3_3566.unknownList = base3_3566_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_3566_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 5), (.pos (.cap 2), 2), (.pos (.cap 3), 2),
    (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 5), (.pos (.floor {1, 3} [0, 2, 4, 8]), 2), (.pos (.floor {1, 4} [0, 2, 5, 9]), 2),
    (.pos (.floor {2, 3} [0, 3, 4]), 2), (.pos (.floor {2, 4} [0, 3, 5]), 2), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 2),
    (.pos (.contact 0 1), 3), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.contact 0 4), 1), (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 3), 3),
    (.pos (.nosilent 0 8 2 4), 3), (.pos (.nosilent 0 9 2 5), 3), (.pos (.sees 0 5 [6, 10, 11, 12]), 5),
    (.pos (.sees 2 5 [6, 10, 11, 12]), 2), (.pos (.sees 3 1 [2, 8, 9]), 2), (.pos (.sees 3 5 [6, 10, 11, 12]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_3566_leafM : List (List ℕ) :=
  [[], [], [], [], [277], [549], [25], [41], [143], [], [], [], [], [], [], [], [], [7232], [7232], [772], [7232]]

/-- The masks are those of the entries. -/
theorem base3_3566_leafM_ok : base3_3566_leafM = base3_3566_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_3566_plainE : base3_3566.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_3566_inj : Function.Injective base3_3566.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_3566_ok : Leaf.okPart base3_3566 [] base3_3566_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_3566_chunk0 : Leaf.unkPartM base3_3566_leaf base3_3566_leafM (List.take 32 base3_3566_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_3566_chunk1 : Leaf.unkPartM base3_3566_leaf base3_3566_leafM (List.take 32 (List.drop 32 base3_3566_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_3566_chunk2 : Leaf.unkPartM base3_3566_leaf base3_3566_leafM (List.take 32 (List.drop 64 base3_3566_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_3566_chunk3 : Leaf.unkPartM base3_3566_leaf base3_3566_leafM (List.take 32 (List.drop 96 base3_3566_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_3566_rest : Leaf.restPart base3_3566 base3_3566_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_3566_checked : Leaf.check base3_3566 [] base3_3566_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_3566) (ok := base3_3566_leaf) (chunks := [(List.take 32 base3_3566_U), (List.take 32 (List.drop 32 base3_3566_U)), (List.take 32 (List.drop 64 base3_3566_U)), (List.take 32 (List.drop 96 base3_3566_U))]) base3_3566_ok rfl ?_ base3_3566_leafM_ok ?_ base3_3566_rest
  · rw [base3_3566_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3566_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3566_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3566_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_3566_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 3567. A private group that is empty is not listed. -/
def base3_3567 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {1, 5}, {3, 4}, {4, 5}, {2, 3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 2, 1, 2, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_3567_nz : NeZero base3_3567.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_3567_U : List (Fin base3_3567.n × Fin base3_3567.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13))]

theorem base3_3567_unknowns : base3_3567.unknownList = base3_3567_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_3567_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 4), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 1),
    (.pos (.floor {1, 3} [0, 2, 4, 8]), 1), (.pos (.floor {3, 4} [0, 4, 5, 10]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 3), 1), (.pos (.pair 1 4 (none : Option (Fin 13))), 1),
    (.pos (.sees 0 5 [6, 9, 11, 12]), 1), (.pos (.sees 4 2 [3, 7, 12]), 1), (.pos (.sees 4 5 [6, 9, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_3567_leafM : List (List ℕ) :=
  [[], [], [], [277], [1073], [], [], [], [], [6720], [4232], [6720]]

/-- The masks are those of the entries. -/
theorem base3_3567_leafM_ok : base3_3567_leafM = base3_3567_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_3567_plainE : base3_3567.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_3567_inj : Function.Injective base3_3567.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_3567_ok : Leaf.okPart base3_3567 [] base3_3567_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_3567_chunk0 : Leaf.unkPartM base3_3567_leaf base3_3567_leafM (List.take 32 base3_3567_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_3567_chunk1 : Leaf.unkPartM base3_3567_leaf base3_3567_leafM (List.take 32 (List.drop 32 base3_3567_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_3567_chunk2 : Leaf.unkPartM base3_3567_leaf base3_3567_leafM (List.take 32 (List.drop 64 base3_3567_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_3567_chunk3 : Leaf.unkPartM base3_3567_leaf base3_3567_leafM (List.take 32 (List.drop 96 base3_3567_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_3567_rest : Leaf.restPart base3_3567 base3_3567_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_3567_checked : Leaf.check base3_3567 [] base3_3567_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_3567) (ok := base3_3567_leaf) (chunks := [(List.take 32 base3_3567_U), (List.take 32 (List.drop 32 base3_3567_U)), (List.take 32 (List.drop 64 base3_3567_U)), (List.take 32 (List.drop 96 base3_3567_U))]) base3_3567_ok rfl ?_ base3_3567_leafM_ok ?_ base3_3567_rest
  · rw [base3_3567_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3567_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3567_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3567_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_3567_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 3568. A private group that is empty is not listed. -/
def base3_3568 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {1, 5}, {2, 3}, {4, 5}, {2, 3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_3568_nz : NeZero base3_3568.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_3568_U : List (Fin base3_3568.n × Fin base3_3568.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13))]

theorem base3_3568_unknowns : base3_3568.unknownList = base3_3568_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_3568_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 6), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 3), 3), (.pos (.cap 4), 2), (.pos (.cap 5), 1),
    (.pos (.cap 10), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 6), (.pos (.floor {2, 4} [0, 3, 5]), 1),
    (.pos (.floor {3, 4} [0, 4, 5]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 8]), 1),
    (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7, 10]), 2), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 7]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 10]), 2),
    (.pos (.floor {1, 2, 4} [0, 2, 3, 5]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 9, 11]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10]), 1),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 1), (.pos (.contact 0 5), 1),
    (.pos (.nosilent 0 7 1 3), 2), (.pos (.pair 1 5 (none : Option (Fin 13))), 1), (.pos (.nosilent 0 8 2 4), 2),
    (.pos (.sees 0 3 [4, 8, 10, 12]), 1), (.pos (.sees 0 5 [6, 9, 11, 12]), 5), (.pos (.sees 1 5 [6, 9, 11, 12]), 1),
    (.pos (.sees 3 5 [6, 9, 11, 12]), 3), (.pos (.sees 4 5 [6, 9, 11, 12]), 2), (.pos (.sees 5 3 [4, 8, 10, 12]), 1),
    (.pos (.sees 10 5 [6, 9, 11, 12]), 1), (.pos (.sees 12 1 [2, 8, 9]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_3568_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [41], [49], [143], [279], [1179], [171], [1309], [45], [2661], [1081], [], [], [], [], [], [], [5392], [6720], [6720], [6720], [6720], [5392], [6720], [772]]

/-- The masks are those of the entries. -/
theorem base3_3568_leafM_ok : base3_3568_leafM = base3_3568_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_3568_plainE : base3_3568.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_3568_inj : Function.Injective base3_3568.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_3568_ok : Leaf.okPart base3_3568 [] base3_3568_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_3568_chunk0 : Leaf.unkPartM base3_3568_leaf base3_3568_leafM (List.take 32 base3_3568_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_3568_chunk1 : Leaf.unkPartM base3_3568_leaf base3_3568_leafM (List.take 32 (List.drop 32 base3_3568_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_3568_chunk2 : Leaf.unkPartM base3_3568_leaf base3_3568_leafM (List.take 32 (List.drop 64 base3_3568_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_3568_chunk3 : Leaf.unkPartM base3_3568_leaf base3_3568_leafM (List.take 32 (List.drop 96 base3_3568_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_3568_rest : Leaf.restPart base3_3568 base3_3568_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_3568_checked : Leaf.check base3_3568 [] base3_3568_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_3568) (ok := base3_3568_leaf) (chunks := [(List.take 32 base3_3568_U), (List.take 32 (List.drop 32 base3_3568_U)), (List.take 32 (List.drop 64 base3_3568_U)), (List.take 32 (List.drop 96 base3_3568_U))]) base3_3568_ok rfl ?_ base3_3568_leafM_ok ?_ base3_3568_rest
  · rw [base3_3568_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3568_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3568_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3568_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_3568_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 3569. A private group that is empty is not listed. -/
def base3_3569 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {1, 5}, {2, 4}, {3, 5}, {4, 5}, {2, 3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_3569_nz : NeZero base3_3569.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_3569_U : List (Fin base3_3569.n × Fin base3_3569.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14))]

theorem base3_3569_unknowns : base3_3569.unknownList = base3_3569_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_3569_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 3), 2),
    (.pos (.cap 7), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 2), (.pos (.floor {2, 4} [0, 3, 5, 10]), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7]), 1), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 7, 10]), 1),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 4), 1), (.pos (.pair 2 3 (none : Option (Fin 14))), 1),
    (.pos (.nosilent 0 8 2 4), 2), (.pos (.pair 3 4 (none : Option (Fin 14))), 1), (.pos (.sees 0 5 [6, 9, 11, 12, 13]), 2),
    (.pos (.sees 1 5 [6, 9, 11, 12, 13]), 1), (.pos (.sees 3 5 [6, 9, 11, 12, 13]), 2), (.pos (.sees 7 5 [6, 9, 11, 12, 13]), 1),
    (.pos (.sees 8 0 [1, 7]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_3569_leafM : List (List ℕ) :=
  [[], [], [], [], [], [1065], [143], [155], [1195], [], [], [], [], [], [14912], [14912], [14912], [14912], [130]]

/-- The masks are those of the entries. -/
theorem base3_3569_leafM_ok : base3_3569_leafM = base3_3569_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_3569_plainE : base3_3569.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_3569_inj : Function.Injective base3_3569.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_3569_ok : Leaf.okPart base3_3569 [] base3_3569_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_3569_chunk0 : Leaf.unkPartM base3_3569_leaf base3_3569_leafM (List.take 32 base3_3569_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_3569_chunk1 : Leaf.unkPartM base3_3569_leaf base3_3569_leafM (List.take 32 (List.drop 32 base3_3569_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_3569_chunk2 : Leaf.unkPartM base3_3569_leaf base3_3569_leafM (List.take 32 (List.drop 64 base3_3569_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_3569_chunk3 : Leaf.unkPartM base3_3569_leaf base3_3569_leafM (List.take 32 (List.drop 96 base3_3569_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_3569_rest : Leaf.restPart base3_3569 base3_3569_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_3569_checked : Leaf.check base3_3569 [] base3_3569_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_3569) (ok := base3_3569_leaf) (chunks := [(List.take 32 base3_3569_U), (List.take 32 (List.drop 32 base3_3569_U)), (List.take 32 (List.drop 64 base3_3569_U)), (List.take 32 (List.drop 96 base3_3569_U))]) base3_3569_ok rfl ?_ base3_3569_leafM_ok ?_ base3_3569_rest
  · rw [base3_3569_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3569_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3569_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3569_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_3569_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 3570. A private group that is empty is not listed. -/
def base3_3570 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {1, 5}, {2, 5}, {3, 4}, {4, 5}, {2, 3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_3570_nz : NeZero base3_3570.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_3570_U : List (Fin base3_3570.n × Fin base3_3570.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14))]

theorem base3_3570_unknowns : base3_3570.unknownList = base3_3570_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_3570_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 4), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 2), (.pos (.floor {1, 3} [0, 2, 4, 8]), 1), (.pos (.floor {2, 3} [0, 3, 4]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 11]), 1), (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 3), 2), (.pos (.nosilent 0 8 2 4), 1),
    (.pos (.sees 0 5 [6, 9, 10, 12, 13]), 2), (.pos (.sees 4 0 [1, 7]), 1), (.pos (.sees 4 5 [6, 9, 10, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_3570_leafM : List (List ℕ) :=
  [[], [], [9], [], [277], [25], [2097], [], [], [], [], [], [13888], [130], [13888]]

/-- The masks are those of the entries. -/
theorem base3_3570_leafM_ok : base3_3570_leafM = base3_3570_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_3570_plainE : base3_3570.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_3570_inj : Function.Injective base3_3570.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_3570_ok : Leaf.okPart base3_3570 [] base3_3570_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_3570_chunk0 : Leaf.unkPartM base3_3570_leaf base3_3570_leafM (List.take 32 base3_3570_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_3570_chunk1 : Leaf.unkPartM base3_3570_leaf base3_3570_leafM (List.take 32 (List.drop 32 base3_3570_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_3570_chunk2 : Leaf.unkPartM base3_3570_leaf base3_3570_leafM (List.take 32 (List.drop 64 base3_3570_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_3570_chunk3 : Leaf.unkPartM base3_3570_leaf base3_3570_leafM (List.take 32 (List.drop 96 base3_3570_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_3570_rest : Leaf.restPart base3_3570 base3_3570_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_3570_checked : Leaf.check base3_3570 [] base3_3570_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_3570) (ok := base3_3570_leaf) (chunks := [(List.take 32 base3_3570_U), (List.take 32 (List.drop 32 base3_3570_U)), (List.take 32 (List.drop 64 base3_3570_U)), (List.take 32 (List.drop 96 base3_3570_U))]) base3_3570_ok rfl ?_ base3_3570_leafM_ok ?_ base3_3570_rest
  · rw [base3_3570_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3570_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3570_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3570_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_3570_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 3571. A private group that is empty is not listed. -/
def base3_3571 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {1, 5}, {3, 4}, {3, 5}, {4, 5}, {2, 3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_3571_nz : NeZero base3_3571.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_3571_U : List (Fin base3_3571.n × Fin base3_3571.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14))]

theorem base3_3571_unknowns : base3_3571.unknownList = base3_3571_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_3571_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 4), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 1),
    (.pos (.floor {1, 3} [0, 2, 4, 8]), 1), (.pos (.floor {3, 4} [0, 4, 5, 10]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 3), 1), (.pos (.pair 1 4 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 5 [6, 9, 11, 12, 13]), 1), (.pos (.sees 4 2 [3, 7, 13]), 1), (.pos (.sees 4 5 [6, 9, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_3571_leafM : List (List ℕ) :=
  [[], [], [], [277], [1073], [], [], [], [], [14912], [8328], [14912]]

/-- The masks are those of the entries. -/
theorem base3_3571_leafM_ok : base3_3571_leafM = base3_3571_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_3571_plainE : base3_3571.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_3571_inj : Function.Injective base3_3571.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_3571_ok : Leaf.okPart base3_3571 [] base3_3571_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_3571_chunk0 : Leaf.unkPartM base3_3571_leaf base3_3571_leafM (List.take 32 base3_3571_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_3571_chunk1 : Leaf.unkPartM base3_3571_leaf base3_3571_leafM (List.take 32 (List.drop 32 base3_3571_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_3571_chunk2 : Leaf.unkPartM base3_3571_leaf base3_3571_leafM (List.take 32 (List.drop 64 base3_3571_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_3571_chunk3 : Leaf.unkPartM base3_3571_leaf base3_3571_leafM (List.take 32 (List.drop 96 base3_3571_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_3571_rest : Leaf.restPart base3_3571 base3_3571_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_3571_checked : Leaf.check base3_3571 [] base3_3571_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_3571) (ok := base3_3571_leaf) (chunks := [(List.take 32 base3_3571_U), (List.take 32 (List.drop 32 base3_3571_U)), (List.take 32 (List.drop 64 base3_3571_U)), (List.take 32 (List.drop 96 base3_3571_U))]) base3_3571_ok rfl ?_ base3_3571_leafM_ok ?_ base3_3571_rest
  · rw [base3_3571_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3571_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3571_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3571_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_3571_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 3572. A private group that is empty is not listed. -/
def base3_3572 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {1, 5}, {3, 4}, {4, 5}, {2, 3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_3572_nz : NeZero base3_3572.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_3572_U : List (Fin base3_3572.n × Fin base3_3572.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13))]

theorem base3_3572_unknowns : base3_3572.unknownList = base3_3572_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_3572_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.cap 5), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 2), (.pos (.floor {2, 4} [0, 3, 5]), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 8, 10]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 9, 11]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 3), 1),
    (.pos (.pair 1 5 (none : Option (Fin 13))), 1), (.pos (.pair 2 3 (none : Option (Fin 13))), 1), (.pos (.sees 0 3 [4, 8, 10, 12]), 1),
    (.pos (.sees 0 5 [6, 9, 11, 12]), 1), (.pos (.sees 3 3 [4, 8, 10, 12]), 1), (.pos (.sees 3 5 [6, 9, 11, 12]), 1),
    (.pos (.sees 5 2 [3, 7, 12]), 1), (.pos (.sees 12 1 [2, 8, 9]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_3572_leafM : List (List ℕ) :=
  [[], [], [], [], [], [41], [143], [1333], [2661], [], [], [], [], [], [5392], [6720], [5392], [6720], [4232], [772]]

/-- The masks are those of the entries. -/
theorem base3_3572_leafM_ok : base3_3572_leafM = base3_3572_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_3572_plainE : base3_3572.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_3572_inj : Function.Injective base3_3572.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_3572_ok : Leaf.okPart base3_3572 [] base3_3572_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_3572_chunk0 : Leaf.unkPartM base3_3572_leaf base3_3572_leafM (List.take 32 base3_3572_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_3572_chunk1 : Leaf.unkPartM base3_3572_leaf base3_3572_leafM (List.take 32 (List.drop 32 base3_3572_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_3572_chunk2 : Leaf.unkPartM base3_3572_leaf base3_3572_leafM (List.take 32 (List.drop 64 base3_3572_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_3572_chunk3 : Leaf.unkPartM base3_3572_leaf base3_3572_leafM (List.take 32 (List.drop 96 base3_3572_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_3572_rest : Leaf.restPart base3_3572 base3_3572_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_3572_checked : Leaf.check base3_3572 [] base3_3572_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_3572) (ok := base3_3572_leaf) (chunks := [(List.take 32 base3_3572_U), (List.take 32 (List.drop 32 base3_3572_U)), (List.take 32 (List.drop 64 base3_3572_U)), (List.take 32 (List.drop 96 base3_3572_U))]) base3_3572_ok rfl ?_ base3_3572_leafM_ok ?_ base3_3572_rest
  · rw [base3_3572_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3572_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3572_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3572_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_3572_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 3573. A private group that is empty is not listed. -/
def base3_3573 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {1, 5}, {3, 5}, {4, 5}, {2, 3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_3573_nz : NeZero base3_3573.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_3573_U : List (Fin base3_3573.n × Fin base3_3573.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13))]

theorem base3_3573_unknowns : base3_3573.unknownList = base3_3573_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_3573_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.cap 4), 1), (.pos (.cap 5), 1), (.pos (.cap 6), 1),
    (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 3), (.pos (.floor {1, 3} [0, 2, 4, 8]), 1), (.pos (.floor {3, 4} [0, 4, 5]), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 8, 9, 10]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 9, 11]), 1),
    (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 10, 11, 12]), 1), (.pos (.contact 0 1), 2), (.pos (.contact 0 3), 1),
    (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 3), 1), (.pos (.pair 1 4 (none : Option (Fin 13))), 1),
    (.pos (.pair 1 5 (none : Option (Fin 13))), 1), (.pos (.pair 1 6 (none : Option (Fin 13))), 1), (.pos (.nosilent 0 8 2 4), 1),
    (.pos (.pair 2 5 (none : Option (Fin 13))), 1), (.pos (.sees 0 2 [3, 7, 12]), 1), (.pos (.sees 0 5 [6, 9, 10, 11, 12]), 1),
    (.pos (.sees 3 1 [2, 8, 9]), 1), (.pos (.sees 4 2 [3, 7, 12]), 1), (.pos (.sees 5 2 [3, 7, 12]), 1),
    (.pos (.sees 6 2 [3, 7, 12]), 1), (.pos (.sees 12 1 [2, 8, 9]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_3573_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [277], [49], [143], [1877], [2661], [7289], [], [], [], [], [], [], [], [], [], [4232], [7744], [772], [4232], [4232], [4232], [772]]

/-- The masks are those of the entries. -/
theorem base3_3573_leafM_ok : base3_3573_leafM = base3_3573_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_3573_plainE : base3_3573.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_3573_inj : Function.Injective base3_3573.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_3573_ok : Leaf.okPart base3_3573 [] base3_3573_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_3573_chunk0 : Leaf.unkPartM base3_3573_leaf base3_3573_leafM (List.take 32 base3_3573_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_3573_chunk1 : Leaf.unkPartM base3_3573_leaf base3_3573_leafM (List.take 32 (List.drop 32 base3_3573_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_3573_chunk2 : Leaf.unkPartM base3_3573_leaf base3_3573_leafM (List.take 32 (List.drop 64 base3_3573_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_3573_chunk3 : Leaf.unkPartM base3_3573_leaf base3_3573_leafM (List.take 32 (List.drop 96 base3_3573_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_3573_rest : Leaf.restPart base3_3573 base3_3573_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_3573_checked : Leaf.check base3_3573 [] base3_3573_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_3573) (ok := base3_3573_leaf) (chunks := [(List.take 32 base3_3573_U), (List.take 32 (List.drop 32 base3_3573_U)), (List.take 32 (List.drop 64 base3_3573_U)), (List.take 32 (List.drop 96 base3_3573_U))]) base3_3573_ok rfl ?_ base3_3573_leafM_ok ?_ base3_3573_rest
  · rw [base3_3573_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3573_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3573_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3573_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_3573_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 3574. A private group that is empty is not listed. -/
def base3_3574 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 5}, {3, 4}, {2, 3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 2, 3, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_3574_nz : NeZero base3_3574.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_3574_U : List (Fin base3_3574.n × Fin base3_3574.n) :=
  [((0 : Fin 11), (0 : Fin 11)), ((0 : Fin 11), (1 : Fin 11)), ((0 : Fin 11), (2 : Fin 11)), ((0 : Fin 11), (3 : Fin 11)), ((0 : Fin 11), (4 : Fin 11)), ((0 : Fin 11), (5 : Fin 11)), ((0 : Fin 11), (6 : Fin 11)), ((0 : Fin 11), (7 : Fin 11)), ((0 : Fin 11), (8 : Fin 11)), ((0 : Fin 11), (9 : Fin 11)), ((0 : Fin 11), (10 : Fin 11)), ((1 : Fin 11), (0 : Fin 11)), ((1 : Fin 11), (2 : Fin 11)), ((1 : Fin 11), (3 : Fin 11)), ((1 : Fin 11), (4 : Fin 11)), ((1 : Fin 11), (5 : Fin 11)), ((1 : Fin 11), (6 : Fin 11)), ((1 : Fin 11), (8 : Fin 11)), ((1 : Fin 11), (9 : Fin 11)), ((1 : Fin 11), (10 : Fin 11)), ((2 : Fin 11), (0 : Fin 11)), ((2 : Fin 11), (1 : Fin 11)), ((2 : Fin 11), (3 : Fin 11)), ((2 : Fin 11), (4 : Fin 11)), ((2 : Fin 11), (5 : Fin 11)), ((2 : Fin 11), (6 : Fin 11)), ((2 : Fin 11), (7 : Fin 11)), ((2 : Fin 11), (9 : Fin 11)), ((2 : Fin 11), (10 : Fin 11)), ((3 : Fin 11), (0 : Fin 11)), ((3 : Fin 11), (1 : Fin 11)), ((3 : Fin 11), (2 : Fin 11)), ((3 : Fin 11), (4 : Fin 11)), ((3 : Fin 11), (5 : Fin 11)), ((3 : Fin 11), (6 : Fin 11)), ((3 : Fin 11), (8 : Fin 11)), ((3 : Fin 11), (9 : Fin 11)), ((4 : Fin 11), (0 : Fin 11)), ((4 : Fin 11), (1 : Fin 11)), ((4 : Fin 11), (2 : Fin 11)), ((4 : Fin 11), (3 : Fin 11)), ((4 : Fin 11), (5 : Fin 11)), ((4 : Fin 11), (6 : Fin 11)), ((4 : Fin 11), (7 : Fin 11)), ((4 : Fin 11), (8 : Fin 11)), ((5 : Fin 11), (0 : Fin 11)), ((5 : Fin 11), (1 : Fin 11)), ((5 : Fin 11), (2 : Fin 11)), ((5 : Fin 11), (3 : Fin 11)), ((5 : Fin 11), (4 : Fin 11)), ((5 : Fin 11), (6 : Fin 11)), ((5 : Fin 11), (7 : Fin 11)), ((5 : Fin 11), (8 : Fin 11)), ((6 : Fin 11), (0 : Fin 11)), ((6 : Fin 11), (1 : Fin 11)), ((6 : Fin 11), (2 : Fin 11)), ((6 : Fin 11), (3 : Fin 11)), ((6 : Fin 11), (4 : Fin 11)), ((6 : Fin 11), (5 : Fin 11)), ((6 : Fin 11), (7 : Fin 11)), ((6 : Fin 11), (9 : Fin 11)), ((7 : Fin 11), (0 : Fin 11)), ((7 : Fin 11), (2 : Fin 11)), ((7 : Fin 11), (4 : Fin 11)), ((7 : Fin 11), (5 : Fin 11)), ((7 : Fin 11), (6 : Fin 11)), ((7 : Fin 11), (8 : Fin 11)), ((7 : Fin 11), (9 : Fin 11)), ((8 : Fin 11), (0 : Fin 11)), ((8 : Fin 11), (1 : Fin 11)), ((8 : Fin 11), (3 : Fin 11)), ((8 : Fin 11), (4 : Fin 11)), ((8 : Fin 11), (5 : Fin 11)), ((8 : Fin 11), (7 : Fin 11)), ((8 : Fin 11), (9 : Fin 11)), ((9 : Fin 11), (0 : Fin 11)), ((9 : Fin 11), (1 : Fin 11)), ((9 : Fin 11), (2 : Fin 11)), ((9 : Fin 11), (3 : Fin 11)), ((9 : Fin 11), (6 : Fin 11)), ((9 : Fin 11), (7 : Fin 11)), ((9 : Fin 11), (8 : Fin 11)), ((10 : Fin 11), (0 : Fin 11)), ((10 : Fin 11), (1 : Fin 11)), ((10 : Fin 11), (2 : Fin 11))]

theorem base3_3574_unknowns : base3_3574.unknownList = base3_3574_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_3574_leaf : List (Row 11 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 1), (.pos (.impossibleFloor {1, 5} [0, 2, 6, 8]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1),
    (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 8]), 1), (.pos (.contact 0 4), 1), (.pos (.pair 1 5 (none : Option (Fin 11))), 1),
    (.pos (.pair 2 4 (none : Option (Fin 11))), 1), (.pos (.sees 0 4 [5, 9, 10]), 1), (.pos (.sees 1 3 [4, 9, 10]), 1),
    (.pos (.sees 2 4 [5, 9, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_3574_leafM : List (List ℕ) :=
  [[], [], [], [], [], [143], [327], [], [], [], [1568], [1552], [1568]]

/-- The masks are those of the entries. -/
theorem base3_3574_leafM_ok : base3_3574_leafM = base3_3574_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_3574_plainE : base3_3574.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_3574_inj : Function.Injective base3_3574.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_3574_ok : Leaf.okPart base3_3574 [] base3_3574_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_3574_chunk0 : Leaf.unkPartM base3_3574_leaf base3_3574_leafM (List.take 32 base3_3574_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_3574_chunk1 : Leaf.unkPartM base3_3574_leaf base3_3574_leafM (List.take 32 (List.drop 32 base3_3574_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_3574_chunk2 : Leaf.unkPartM base3_3574_leaf base3_3574_leafM (List.take 32 (List.drop 64 base3_3574_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_3574_rest : Leaf.restPart base3_3574 base3_3574_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_3574_checked : Leaf.check base3_3574 [] base3_3574_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_3574) (ok := base3_3574_leaf) (chunks := [(List.take 32 base3_3574_U), (List.take 32 (List.drop 32 base3_3574_U)), (List.take 32 (List.drop 64 base3_3574_U))]) base3_3574_ok rfl ?_ base3_3574_leafM_ok ?_ base3_3574_rest
  · rw [base3_3574_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3574_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3574_chunk1
    rcases List.mem_singleton.mp hc with rfl
    exact base3_3574_chunk2

/-- The labels, the sizes of their classes and the ordered edge total of
representative 3575. A private group that is empty is not listed. -/
def base3_3575 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 5}, {2, 3}, {3, 4}, {4, 5}, {2, 3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_3575_nz : NeZero base3_3575.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_3575_U : List (Fin base3_3575.n × Fin base3_3575.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13))]

theorem base3_3575_unknowns : base3_3575.unknownList = base3_3575_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_3575_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 1), 1), (.pos (.cap 4), 1),
    (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7, 9]), 1), (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 10]), 1),
    (.pos (.contact 0 2), 1), (.pos (.pair 1 2 (none : Option (Fin 13))), 1), (.pos (.pair 2 4 (none : Option (Fin 13))), 1),
    (.pos (.sees 0 5 [6, 8, 11, 12]), 1), (.pos (.sees 1 5 [6, 8, 11, 12]), 1), (.pos (.sees 4 5 [6, 8, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_3575_leafM : List (List ℕ) :=
  [[], [], [], [], [667], [1075], [], [], [], [6464], [6464], [6464]]

/-- The masks are those of the entries. -/
theorem base3_3575_leafM_ok : base3_3575_leafM = base3_3575_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_3575_plainE : base3_3575.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_3575_inj : Function.Injective base3_3575.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_3575_ok : Leaf.okPart base3_3575 [] base3_3575_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_3575_chunk0 : Leaf.unkPartM base3_3575_leaf base3_3575_leafM (List.take 32 base3_3575_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_3575_chunk1 : Leaf.unkPartM base3_3575_leaf base3_3575_leafM (List.take 32 (List.drop 32 base3_3575_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_3575_chunk2 : Leaf.unkPartM base3_3575_leaf base3_3575_leafM (List.take 32 (List.drop 64 base3_3575_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_3575_chunk3 : Leaf.unkPartM base3_3575_leaf base3_3575_leafM (List.take 32 (List.drop 96 base3_3575_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_3575_rest : Leaf.restPart base3_3575 base3_3575_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_3575_checked : Leaf.check base3_3575 [] base3_3575_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_3575) (ok := base3_3575_leaf) (chunks := [(List.take 32 base3_3575_U), (List.take 32 (List.drop 32 base3_3575_U)), (List.take 32 (List.drop 64 base3_3575_U)), (List.take 32 (List.drop 96 base3_3575_U))]) base3_3575_ok rfl ?_ base3_3575_leafM_ok ?_ base3_3575_rest
  · rw [base3_3575_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3575_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3575_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3575_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_3575_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 3576. A private group that is empty is not listed. -/
def base3_3576 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 5}, {2, 5}, {3, 4}, {2, 3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 2, 2, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_3576_nz : NeZero base3_3576.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_3576_U : List (Fin base3_3576.n × Fin base3_3576.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((1 : Fin 12), (11 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (7 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((2 : Fin 12), (11 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (8 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (8 : Fin 12)), ((4 : Fin 12), (9 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (9 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (10 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (2 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (10 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (3 : Fin 12)), ((8 : Fin 12), (4 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (7 : Fin 12)), ((8 : Fin 12), (10 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (4 : Fin 12)), ((9 : Fin 12), (5 : Fin 12)), ((9 : Fin 12), (10 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (6 : Fin 12)), ((10 : Fin 12), (7 : Fin 12)), ((10 : Fin 12), (8 : Fin 12)), ((10 : Fin 12), (9 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (1 : Fin 12)), ((11 : Fin 12), (2 : Fin 12))]

theorem base3_3576_unknowns : base3_3576.unknownList = base3_3576_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_3576_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.paircap 4 5), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 2), (.pos (.floor {2, 3} [0, 3, 4]), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 8, 9]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 10]), 1),
    (.pos (.contact 0 1), 1), (.pos (.nosilent 0 7 1 3), 1), (.pos (.sees 0 4 [5, 10, 11]), 1),
    (.pos (.sees 0 5 [6, 8, 9, 11]), 1), (.pos (.sees 3 4 [5, 10, 11]), 1), (.pos (.sees 11 1 [2, 8]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_3576_leafM : List (List ℕ) :=
  [[], [], [], [], [], [25], [143], [845], [1077], [], [], [3104], [2880], [3104], [260]]

/-- The masks are those of the entries. -/
theorem base3_3576_leafM_ok : base3_3576_leafM = base3_3576_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_3576_plainE : base3_3576.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_3576_inj : Function.Injective base3_3576.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_3576_ok : Leaf.okPart base3_3576 [] base3_3576_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_3576_chunk0 : Leaf.unkPartM base3_3576_leaf base3_3576_leafM (List.take 32 base3_3576_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_3576_chunk1 : Leaf.unkPartM base3_3576_leaf base3_3576_leafM (List.take 32 (List.drop 32 base3_3576_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_3576_chunk2 : Leaf.unkPartM base3_3576_leaf base3_3576_leafM (List.take 32 (List.drop 64 base3_3576_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_3576_chunk3 : Leaf.unkPartM base3_3576_leaf base3_3576_leafM (List.take 32 (List.drop 96 base3_3576_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_3576_rest : Leaf.restPart base3_3576 base3_3576_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_3576_checked : Leaf.check base3_3576 [] base3_3576_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_3576) (ok := base3_3576_leaf) (chunks := [(List.take 32 base3_3576_U), (List.take 32 (List.drop 32 base3_3576_U)), (List.take 32 (List.drop 64 base3_3576_U)), (List.take 32 (List.drop 96 base3_3576_U))]) base3_3576_ok rfl ?_ base3_3576_leafM_ok ?_ base3_3576_rest
  · rw [base3_3576_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3576_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3576_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3576_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_3576_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 3577. A private group that is empty is not listed. -/
def base3_3577 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 5}, {3, 4}, {3, 5}, {2, 3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_3577_nz : NeZero base3_3577.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_3577_U : List (Fin base3_3577.n × Fin base3_3577.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((1 : Fin 12), (11 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (7 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((2 : Fin 12), (11 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (8 : Fin 12)), ((3 : Fin 12), (9 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (10 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (2 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (10 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (3 : Fin 12)), ((8 : Fin 12), (4 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (7 : Fin 12)), ((8 : Fin 12), (9 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (3 : Fin 12)), ((9 : Fin 12), (6 : Fin 12)), ((9 : Fin 12), (7 : Fin 12)), ((9 : Fin 12), (8 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (5 : Fin 12)), ((10 : Fin 12), (7 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (1 : Fin 12)), ((11 : Fin 12), (2 : Fin 12))]

theorem base3_3577_unknowns : base3_3577.unknownList = base3_3577_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_3577_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 5), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 1),
    (.pos (.floor {1, 4} [0, 2, 5]), 1), (.pos (.floor {3, 4} [0, 4, 5, 9]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 3), 1), (.pos (.pair 1 5 (none : Option (Fin 12))), 1),
    (.pos (.sees 0 5 [6, 8, 10, 11]), 1), (.pos (.sees 5 2 [3, 7, 11]), 1), (.pos (.sees 5 5 [6, 8, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_3577_leafM : List (List ℕ) :=
  [[], [], [], [37], [561], [], [], [], [], [3392], [2184], [3392]]

/-- The masks are those of the entries. -/
theorem base3_3577_leafM_ok : base3_3577_leafM = base3_3577_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_3577_plainE : base3_3577.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_3577_inj : Function.Injective base3_3577.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_3577_ok : Leaf.okPart base3_3577 [] base3_3577_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_3577_chunk0 : Leaf.unkPartM base3_3577_leaf base3_3577_leafM (List.take 32 base3_3577_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_3577_chunk1 : Leaf.unkPartM base3_3577_leaf base3_3577_leafM (List.take 32 (List.drop 32 base3_3577_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_3577_chunk2 : Leaf.unkPartM base3_3577_leaf base3_3577_leafM (List.take 32 (List.drop 64 base3_3577_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_3577_chunk3 : Leaf.unkPartM base3_3577_leaf base3_3577_leafM (List.take 32 (List.drop 96 base3_3577_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_3577_rest : Leaf.restPart base3_3577 base3_3577_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_3577_checked : Leaf.check base3_3577 [] base3_3577_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_3577) (ok := base3_3577_leaf) (chunks := [(List.take 32 base3_3577_U), (List.take 32 (List.drop 32 base3_3577_U)), (List.take 32 (List.drop 64 base3_3577_U)), (List.take 32 (List.drop 96 base3_3577_U))]) base3_3577_ok rfl ?_ base3_3577_leafM_ok ?_ base3_3577_rest
  · rw [base3_3577_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3577_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3577_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3577_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_3577_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 3578. A private group that is empty is not listed. -/
def base3_3578 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 5}, {3, 4}, {3, 5}, {4, 5}, {2, 3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_3578_nz : NeZero base3_3578.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_3578_U : List (Fin base3_3578.n × Fin base3_3578.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13))]

theorem base3_3578_unknowns : base3_3578.unknownList = base3_3578_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_3578_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 6), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 1),
    (.pos (.floor {1, 5} [0, 2, 6, 8]), 1), (.pos (.floor {3, 5} [0, 4, 6, 10]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 3), 1), (.pos (.pair 1 6 (none : Option (Fin 13))), 1),
    (.pos (.sees 0 4 [5, 9, 11, 12]), 1), (.pos (.sees 6 2 [3, 7, 12]), 1), (.pos (.sees 6 4 [5, 9, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_3578_leafM : List (List ℕ) :=
  [[], [], [], [325], [1105], [], [], [], [], [6688], [4232], [6688]]

/-- The masks are those of the entries. -/
theorem base3_3578_leafM_ok : base3_3578_leafM = base3_3578_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_3578_plainE : base3_3578.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_3578_inj : Function.Injective base3_3578.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_3578_ok : Leaf.okPart base3_3578 [] base3_3578_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_3578_chunk0 : Leaf.unkPartM base3_3578_leaf base3_3578_leafM (List.take 32 base3_3578_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_3578_chunk1 : Leaf.unkPartM base3_3578_leaf base3_3578_leafM (List.take 32 (List.drop 32 base3_3578_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_3578_chunk2 : Leaf.unkPartM base3_3578_leaf base3_3578_leafM (List.take 32 (List.drop 64 base3_3578_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_3578_chunk3 : Leaf.unkPartM base3_3578_leaf base3_3578_leafM (List.take 32 (List.drop 96 base3_3578_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_3578_rest : Leaf.restPart base3_3578 base3_3578_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_3578_checked : Leaf.check base3_3578 [] base3_3578_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_3578) (ok := base3_3578_leaf) (chunks := [(List.take 32 base3_3578_U), (List.take 32 (List.drop 32 base3_3578_U)), (List.take 32 (List.drop 64 base3_3578_U)), (List.take 32 (List.drop 96 base3_3578_U))]) base3_3578_ok rfl ?_ base3_3578_leafM_ok ?_ base3_3578_rest
  · rw [base3_3578_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3578_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3578_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3578_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_3578_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 3579. A private group that is empty is not listed. -/
def base3_3579 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 5}, {3, 5}, {4, 5}, {2, 3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_3579_nz : NeZero base3_3579.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_3579_U : List (Fin base3_3579.n × Fin base3_3579.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15))]

theorem base3_3579_unknowns : base3_3579.unknownList = base3_3579_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_3579_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.floor {0, 2} [0, 1, 3, 7]), 1), (.pos (.floor {0, 3} [0, 1, 4, 8]), 1), (.pos (.floor {0, 4} [0, 1, 5, 9]), 1),
    (.pos (.contact 0 2), 2), (.pos (.contact 0 3), 1), (.pos (.contact 0 5), 1),
    (.pos (.pair 1 2 (none : Option (Fin 15))), 1), (.pos (.nosilent 0 7 1 3), 1), (.pos (.nosilent 0 8 1 4), 1),
    (.pos (.nosilent 0 9 1 5), 1), (.pos (.nosilent 0 10 2 3), 2), (.pos (.sees 0 5 [6, 11, 12, 13, 14]), 2),
    (.pos (.sees 1 5 [6, 11, 12, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_3579_leafM : List (List ℕ) :=
  [[], [], [17], [139], [275], [547], [], [], [], [], [], [], [], [], [30784], [30784]]

/-- The masks are those of the entries. -/
theorem base3_3579_leafM_ok : base3_3579_leafM = base3_3579_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_3579_plainE : base3_3579.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_3579_inj : Function.Injective base3_3579.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_3579_ok : Leaf.okPart base3_3579 [] base3_3579_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_3579_chunk0 : Leaf.unkPartM base3_3579_leaf base3_3579_leafM (List.take 32 base3_3579_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_3579_chunk1 : Leaf.unkPartM base3_3579_leaf base3_3579_leafM (List.take 32 (List.drop 32 base3_3579_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_3579_chunk2 : Leaf.unkPartM base3_3579_leaf base3_3579_leafM (List.take 32 (List.drop 64 base3_3579_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_3579_chunk3 : Leaf.unkPartM base3_3579_leaf base3_3579_leafM (List.take 32 (List.drop 96 base3_3579_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_3579_chunk4 : Leaf.unkPartM base3_3579_leaf base3_3579_leafM (List.take 32 (List.drop 128 base3_3579_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_3579_rest : Leaf.restPart base3_3579 base3_3579_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_3579_checked : Leaf.check base3_3579 [] base3_3579_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_3579) (ok := base3_3579_leaf) (chunks := [(List.take 32 base3_3579_U), (List.take 32 (List.drop 32 base3_3579_U)), (List.take 32 (List.drop 64 base3_3579_U)), (List.take 32 (List.drop 96 base3_3579_U)), (List.take 32 (List.drop 128 base3_3579_U))]) base3_3579_ok rfl ?_ base3_3579_leafM_ok ?_ base3_3579_rest
  · rw [base3_3579_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3579_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3579_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3579_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_3579_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_3579_chunk4

end Erdos151
