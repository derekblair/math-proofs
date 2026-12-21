import MathProofs.Erdos151.RamseyClassFast

/-! Representatives 280 to 299 of the count triple (8, 17, 36) at 131 edges.
Every representative is a configuration with one leaf whose certificate the kernel
checks in parts: the entries, the unknowns in chunks (by the values of their positions and
the bit masks of their lists), and the remaining conditions. The unknowns are listed once;
the chunks are cuts of that list. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
representative 280. A private group may be empty. -/
def base1_0280 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 3}, {2, 4}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 5}],
   [8, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 2, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0280_nz : NeZero base1_0280.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0280_U : List (Fin base1_0280.n × Fin base1_0280.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (10 : Fin 14))]

theorem base1_0280_unknowns : base1_0280.unknownList = base1_0280_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0280_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {1} [0, 2]), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3]), 1), (.pos (.impossibleFloor {1, 2} [0, 2, 3]), 1),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 3), 1),
    (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 3 4), 1),
    (.pos (.nosilent 0 9 3 5), 1), (.pos (.sees 0 5 [6, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0280_leafM : List (List ℕ) :=
  [[], [5], [17], [], [], [], [], [], [], [], [], [], [], [14400]]

/-- The masks are those of the entries. -/
theorem base1_0280_leafM_ok : base1_0280_leafM = base1_0280_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_0280_plainE : base1_0280.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0280_inj : Function.Injective base1_0280.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0280_ok : Leaf.okPart base1_0280 [] base1_0280_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0280_chunk0 : Leaf.unkPartM base1_0280_leaf base1_0280_leafM (List.take 32 base1_0280_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0280_chunk1 : Leaf.unkPartM base1_0280_leaf base1_0280_leafM (List.take 32 (List.drop 32 base1_0280_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0280_chunk2 : Leaf.unkPartM base1_0280_leaf base1_0280_leafM (List.take 32 (List.drop 64 base1_0280_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0280_chunk3 : Leaf.unkPartM base1_0280_leaf base1_0280_leafM (List.take 32 (List.drop 96 base1_0280_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0280_chunk4 : Leaf.unkPartM base1_0280_leaf base1_0280_leafM (List.take 32 (List.drop 128 base1_0280_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0280_rest : Leaf.restPart base1_0280 base1_0280_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0280_checked : Leaf.check base1_0280 [] base1_0280_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0280) (ok := base1_0280_leaf) (chunks := [(List.take 32 base1_0280_U), (List.take 32 (List.drop 32 base1_0280_U)), (List.take 32 (List.drop 64 base1_0280_U)), (List.take 32 (List.drop 96 base1_0280_U)), (List.take 32 (List.drop 128 base1_0280_U))]) base1_0280_ok rfl ?_ base1_0280_leafM_ok ?_ base1_0280_rest
  · rw [base1_0280_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0280_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0280_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0280_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0280_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0280_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 281. A private group may be empty. -/
def base1_0281 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 1, 5}],
   [8, 4, 4, 4, 3, 2, 0, 1, 1, 1, 2, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0281_nz : NeZero base1_0281.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0281_U : List (Fin base1_0281.n × Fin base1_0281.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (9 : Fin 13))]

theorem base1_0281_unknowns : base1_0281.unknownList = base1_0281_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0281_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {0} [0, 1]), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3]), 1), (.pos (.impossibleFloor {1, 2} [0, 2, 3]), 1),
    (.pos (.impossibleFloor {2, 3} [0, 3, 4, 8]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1), (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.nosilent 0 8 3 4), 1), (.pos (.nosilent 0 9 3 5), 1), (.pos (.sees 0 5 [6, 10, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0281_leafM : List (List ℕ) :=
  [[], [3], [17], [], [], [], [], [], [], [], [], [], [], [], [7232]]

/-- The masks are those of the entries. -/
theorem base1_0281_leafM_ok : base1_0281_leafM = base1_0281_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_0281_plainE : base1_0281.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0281_inj : Function.Injective base1_0281.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0281_ok : Leaf.okPart base1_0281 [] base1_0281_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0281_chunk0 : Leaf.unkPartM base1_0281_leaf base1_0281_leafM (List.take 32 base1_0281_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0281_chunk1 : Leaf.unkPartM base1_0281_leaf base1_0281_leafM (List.take 32 (List.drop 32 base1_0281_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0281_chunk2 : Leaf.unkPartM base1_0281_leaf base1_0281_leafM (List.take 32 (List.drop 64 base1_0281_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0281_chunk3 : Leaf.unkPartM base1_0281_leaf base1_0281_leafM (List.take 32 (List.drop 96 base1_0281_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0281_rest : Leaf.restPart base1_0281 base1_0281_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0281_checked : Leaf.check base1_0281 [] base1_0281_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0281) (ok := base1_0281_leaf) (chunks := [(List.take 32 base1_0281_U), (List.take 32 (List.drop 32 base1_0281_U)), (List.take 32 (List.drop 64 base1_0281_U)), (List.take 32 (List.drop 96 base1_0281_U))]) base1_0281_ok rfl ?_ base1_0281_leafM_ok ?_ base1_0281_rest
  · rw [base1_0281_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0281_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0281_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0281_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0281_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 282. A private group may be empty. -/
def base1_0282 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 1, 5}],
   [8, 4, 4, 4, 4, 1, 0, 1, 1, 1, 1, 4, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0282_nz : NeZero base1_0282.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0282_U : List (Fin base1_0282.n × Fin base1_0282.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (9 : Fin 13))]

theorem base1_0282_unknowns : base1_0282.unknownList = base1_0282_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0282_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {1} [0, 2]), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3]), 1), (.pos (.impossibleFloor {0, 3} [0, 1, 4]), 1),
    (.pos (.impossibleFloor {1, 2} [0, 2, 3]), 1), (.pos (.impossibleFloor {1, 3} [0, 2, 4]), 1), (.pos (.impossibleFloor {2, 3} [0, 3, 4, 8]), 1),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.impossibleFloor {0, 1, 3} [0, 1, 2, 4, 7]), 1), (.pos (.impossibleFloor {0, 2, 3} [0, 1, 3, 4, 8]), 1),
    (.pos (.impossibleFloor {1, 2, 3} [0, 2, 3, 4, 8]), 1), (.pos (.impossibleFloor {0, 1, 2, 3} [0, 1, 2, 3, 4, 7, 8]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 4), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 3 4), 1),
    (.pos (.sees 0 4 [5, 9, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0282_leafM : List (List ℕ) :=
  [[], [5], [9], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [2592]]

/-- The masks are those of the entries. -/
theorem base1_0282_leafM_ok : base1_0282_leafM = base1_0282_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_0282_plainE : base1_0282.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0282_inj : Function.Injective base1_0282.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0282_ok : Leaf.okPart base1_0282 [] base1_0282_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0282_chunk0 : Leaf.unkPartM base1_0282_leaf base1_0282_leafM (List.take 32 base1_0282_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0282_chunk1 : Leaf.unkPartM base1_0282_leaf base1_0282_leafM (List.take 32 (List.drop 32 base1_0282_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0282_chunk2 : Leaf.unkPartM base1_0282_leaf base1_0282_leafM (List.take 32 (List.drop 64 base1_0282_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0282_chunk3 : Leaf.unkPartM base1_0282_leaf base1_0282_leafM (List.take 32 (List.drop 96 base1_0282_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0282_rest : Leaf.restPart base1_0282 base1_0282_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0282_checked : Leaf.check base1_0282 [] base1_0282_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0282) (ok := base1_0282_leaf) (chunks := [(List.take 32 base1_0282_U), (List.take 32 (List.drop 32 base1_0282_U)), (List.take 32 (List.drop 64 base1_0282_U)), (List.take 32 (List.drop 96 base1_0282_U))]) base1_0282_ok rfl ?_ base1_0282_leafM_ok ?_ base1_0282_rest
  · rw [base1_0282_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0282_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0282_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0282_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0282_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 283. A private group may be empty. -/
def base1_0283 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 3}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 5}],
   [8, 4, 4, 4, 2, 2, 1, 1, 1, 1, 2, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0283_nz : NeZero base1_0283.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0283_U : List (Fin base1_0283.n × Fin base1_0283.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (10 : Fin 14))]

theorem base1_0283_unknowns : base1_0283.unknownList = base1_0283_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0283_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 4 5), 1), (.pos (.floor {1} [0, 2]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3]), 1), (.pos (.impossibleFloor {1, 2} [0, 2, 3]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 10]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 3 4), 1),
    (.pos (.sees 0 5 [6, 9, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0283_leafM : List (List ℕ) :=
  [[], [], [5], [], [], [], [1073], [], [], [], [], [], [14912]]

/-- The masks are those of the entries. -/
theorem base1_0283_leafM_ok : base1_0283_leafM = base1_0283_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_0283_plainE : base1_0283.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0283_inj : Function.Injective base1_0283.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0283_ok : Leaf.okPart base1_0283 [] base1_0283_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0283_chunk0 : Leaf.unkPartM base1_0283_leaf base1_0283_leafM (List.take 32 base1_0283_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0283_chunk1 : Leaf.unkPartM base1_0283_leaf base1_0283_leafM (List.take 32 (List.drop 32 base1_0283_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0283_chunk2 : Leaf.unkPartM base1_0283_leaf base1_0283_leafM (List.take 32 (List.drop 64 base1_0283_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0283_chunk3 : Leaf.unkPartM base1_0283_leaf base1_0283_leafM (List.take 32 (List.drop 96 base1_0283_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0283_chunk4 : Leaf.unkPartM base1_0283_leaf base1_0283_leafM (List.take 32 (List.drop 128 base1_0283_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0283_rest : Leaf.restPart base1_0283 base1_0283_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0283_checked : Leaf.check base1_0283 [] base1_0283_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0283) (ok := base1_0283_leaf) (chunks := [(List.take 32 base1_0283_U), (List.take 32 (List.drop 32 base1_0283_U)), (List.take 32 (List.drop 64 base1_0283_U)), (List.take 32 (List.drop 96 base1_0283_U)), (List.take 32 (List.drop 128 base1_0283_U))]) base1_0283_ok rfl ?_ base1_0283_leafM_ok ?_ base1_0283_rest
  · rw [base1_0283_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0283_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0283_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0283_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0283_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0283_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 284. A private group may be empty. -/
def base1_0284 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 3}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 5}],
   [8, 4, 4, 4, 3, 2, 0, 1, 1, 1, 1, 1, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0284_nz : NeZero base1_0284.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0284_U : List (Fin base1_0284.n × Fin base1_0284.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (10 : Fin 14))]

theorem base1_0284_unknowns : base1_0284.unknownList = base1_0284_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0284_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3]), 1), (.pos (.impossibleFloor {1, 2} [0, 2, 3]), 1),
    (.pos (.impossibleFloor {2, 3} [0, 3, 4, 8]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.nosilent 0 8 3 4), 1), (.pos (.sees 0 5 [6, 9, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0284_leafM : List (List ℕ) :=
  [[], [17], [33], [], [], [], [], [], [], [], [], [], [], [14912]]

/-- The masks are those of the entries. -/
theorem base1_0284_leafM_ok : base1_0284_leafM = base1_0284_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_0284_plainE : base1_0284.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0284_inj : Function.Injective base1_0284.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0284_ok : Leaf.okPart base1_0284 [] base1_0284_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0284_chunk0 : Leaf.unkPartM base1_0284_leaf base1_0284_leafM (List.take 32 base1_0284_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0284_chunk1 : Leaf.unkPartM base1_0284_leaf base1_0284_leafM (List.take 32 (List.drop 32 base1_0284_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0284_chunk2 : Leaf.unkPartM base1_0284_leaf base1_0284_leafM (List.take 32 (List.drop 64 base1_0284_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0284_chunk3 : Leaf.unkPartM base1_0284_leaf base1_0284_leafM (List.take 32 (List.drop 96 base1_0284_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0284_chunk4 : Leaf.unkPartM base1_0284_leaf base1_0284_leafM (List.take 32 (List.drop 128 base1_0284_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0284_rest : Leaf.restPart base1_0284 base1_0284_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0284_checked : Leaf.check base1_0284 [] base1_0284_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0284) (ok := base1_0284_leaf) (chunks := [(List.take 32 base1_0284_U), (List.take 32 (List.drop 32 base1_0284_U)), (List.take 32 (List.drop 64 base1_0284_U)), (List.take 32 (List.drop 96 base1_0284_U)), (List.take 32 (List.drop 128 base1_0284_U))]) base1_0284_ok rfl ?_ base1_0284_leafM_ok ?_ base1_0284_rest
  · rw [base1_0284_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0284_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0284_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0284_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0284_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0284_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 285. A private group may be empty. -/
def base1_0285 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 4}, {3, 5}, {4, 5}, {0, 1, 5}],
   [8, 4, 4, 3, 3, 2, 1, 1, 3, 3, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0285_nz : NeZero base1_0285.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0285_U : List (Fin base1_0285.n × Fin base1_0285.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (8 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (9 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (11 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (8 : Fin 12)), ((4 : Fin 12), (10 : Fin 12)), ((4 : Fin 12), (11 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (9 : Fin 12)), ((5 : Fin 12), (11 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (10 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (2 : Fin 12)), ((8 : Fin 12), (4 : Fin 12)), ((8 : Fin 12), (6 : Fin 12)), ((8 : Fin 12), (7 : Fin 12)), ((8 : Fin 12), (9 : Fin 12)), ((8 : Fin 12), (11 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (3 : Fin 12)), ((9 : Fin 12), (5 : Fin 12)), ((9 : Fin 12), (7 : Fin 12)), ((9 : Fin 12), (8 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (4 : Fin 12)), ((10 : Fin 12), (7 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (3 : Fin 12)), ((11 : Fin 12), (4 : Fin 12)), ((11 : Fin 12), (5 : Fin 12)), ((11 : Fin 12), (8 : Fin 12))]

theorem base1_0285_unknowns : base1_0285.unknownList = base1_0285_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0285_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 3 5), 1), (.pos (.paircap 4 6), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {2, 4} [0, 3, 5, 8]), 1), (.pos (.innerFloor {2, 4} [0, 3, 5, 8]), 1),
    (.pos (.floor {3, 5} [0, 4, 6, 9]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 2), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0285_leafM : List (List ℕ) :=
  [[], [], [], [], [], [297], [593], [], [], []]

/-- The masks are those of the entries. -/
theorem base1_0285_leafM_ok : base1_0285_leafM = base1_0285_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_0285_plainE : base1_0285.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0285_inj : Function.Injective base1_0285.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0285_ok : Leaf.okPart base1_0285 [] base1_0285_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0285_chunk0 : Leaf.unkPartM base1_0285_leaf base1_0285_leafM (List.take 32 base1_0285_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0285_chunk1 : Leaf.unkPartM base1_0285_leaf base1_0285_leafM (List.take 32 (List.drop 32 base1_0285_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0285_chunk2 : Leaf.unkPartM base1_0285_leaf base1_0285_leafM (List.take 32 (List.drop 64 base1_0285_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0285_chunk3 : Leaf.unkPartM base1_0285_leaf base1_0285_leafM (List.take 32 (List.drop 96 base1_0285_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0285_rest : Leaf.restPart base1_0285 base1_0285_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0285_checked : Leaf.check base1_0285 [] base1_0285_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0285) (ok := base1_0285_leaf) (chunks := [(List.take 32 base1_0285_U), (List.take 32 (List.drop 32 base1_0285_U)), (List.take 32 (List.drop 64 base1_0285_U)), (List.take 32 (List.drop 96 base1_0285_U))]) base1_0285_ok rfl ?_ base1_0285_leafM_ok ?_ base1_0285_rest
  · rw [base1_0285_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0285_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0285_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0285_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0285_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 286. A private group may be empty. -/
def base1_0286 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 5}],
   [8, 4, 4, 3, 3, 2, 1, 1, 2, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0286_nz : NeZero base1_0286.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0286_U : List (Fin base1_0286.n × Fin base1_0286.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (10 : Fin 14))]

theorem base1_0286_unknowns : base1_0286.unknownList = base1_0286_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0286_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 5), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1),
    (.pos (.floor {2, 4} [0, 3, 5, 8]), 1), (.pos (.floor {3, 4} [0, 4, 5, 10]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.pair 1 5 (none : Option (Fin 14))), 1),
    (.pos (.pair 2 5 (none : Option (Fin 14))), 1), (.pos (.sees 0 5 [6, 9, 11, 12, 13]), 1), (.pos (.sees 5 5 [6, 9, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0286_leafM : List (List ℕ) :=
  [[], [], [], [297], [1073], [], [], [], [], [], [14912], [14912]]

/-- The masks are those of the entries. -/
theorem base1_0286_leafM_ok : base1_0286_leafM = base1_0286_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_0286_plainE : base1_0286.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0286_inj : Function.Injective base1_0286.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0286_ok : Leaf.okPart base1_0286 [] base1_0286_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0286_chunk0 : Leaf.unkPartM base1_0286_leaf base1_0286_leafM (List.take 32 base1_0286_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0286_chunk1 : Leaf.unkPartM base1_0286_leaf base1_0286_leafM (List.take 32 (List.drop 32 base1_0286_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0286_chunk2 : Leaf.unkPartM base1_0286_leaf base1_0286_leafM (List.take 32 (List.drop 64 base1_0286_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0286_chunk3 : Leaf.unkPartM base1_0286_leaf base1_0286_leafM (List.take 32 (List.drop 96 base1_0286_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0286_chunk4 : Leaf.unkPartM base1_0286_leaf base1_0286_leafM (List.take 32 (List.drop 128 base1_0286_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0286_rest : Leaf.restPart base1_0286 base1_0286_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0286_checked : Leaf.check base1_0286 [] base1_0286_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0286) (ok := base1_0286_leaf) (chunks := [(List.take 32 base1_0286_U), (List.take 32 (List.drop 32 base1_0286_U)), (List.take 32 (List.drop 64 base1_0286_U)), (List.take 32 (List.drop 96 base1_0286_U)), (List.take 32 (List.drop 128 base1_0286_U))]) base1_0286_ok rfl ?_ base1_0286_leafM_ok ?_ base1_0286_rest
  · rw [base1_0286_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0286_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0286_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0286_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0286_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0286_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 287. A private group may be empty. -/
def base1_0287 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 4}, {3, 5}, {4, 5}, {0, 1, 5}],
   [8, 4, 4, 4, 3, 2, 0, 1, 2, 3, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0287_nz : NeZero base1_0287.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0287_U : List (Fin base1_0287.n × Fin base1_0287.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (8 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (9 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (11 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (8 : Fin 12)), ((4 : Fin 12), (10 : Fin 12)), ((4 : Fin 12), (11 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (9 : Fin 12)), ((5 : Fin 12), (11 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (10 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (2 : Fin 12)), ((8 : Fin 12), (4 : Fin 12)), ((8 : Fin 12), (6 : Fin 12)), ((8 : Fin 12), (7 : Fin 12)), ((8 : Fin 12), (9 : Fin 12)), ((8 : Fin 12), (11 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (3 : Fin 12)), ((9 : Fin 12), (5 : Fin 12)), ((9 : Fin 12), (7 : Fin 12)), ((9 : Fin 12), (8 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (4 : Fin 12)), ((10 : Fin 12), (7 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (3 : Fin 12)), ((11 : Fin 12), (4 : Fin 12)), ((11 : Fin 12), (5 : Fin 12)), ((11 : Fin 12), (8 : Fin 12))]

theorem base1_0287_unknowns : base1_0287.unknownList = base1_0287_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0287_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {1} [0, 2]), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1),
    (.pos (.impossibleFloor {0, 2} [0, 1, 3]), 1), (.pos (.impossibleFloor {1, 2} [0, 2, 3]), 1), (.pos (.impossibleFloor {2, 4} [0, 3, 5, 8]), 1),
    (.pos (.floor {3, 5} [0, 4, 6, 9]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.sees 0 4 [5, 8, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0287_leafM : List (List ℕ) :=
  [[], [5], [], [], [], [], [593], [], [], [], [], [1312]]

/-- The masks are those of the entries. -/
theorem base1_0287_leafM_ok : base1_0287_leafM = base1_0287_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_0287_plainE : base1_0287.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0287_inj : Function.Injective base1_0287.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0287_ok : Leaf.okPart base1_0287 [] base1_0287_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0287_chunk0 : Leaf.unkPartM base1_0287_leaf base1_0287_leafM (List.take 32 base1_0287_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0287_chunk1 : Leaf.unkPartM base1_0287_leaf base1_0287_leafM (List.take 32 (List.drop 32 base1_0287_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0287_chunk2 : Leaf.unkPartM base1_0287_leaf base1_0287_leafM (List.take 32 (List.drop 64 base1_0287_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0287_chunk3 : Leaf.unkPartM base1_0287_leaf base1_0287_leafM (List.take 32 (List.drop 96 base1_0287_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0287_rest : Leaf.restPart base1_0287 base1_0287_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0287_checked : Leaf.check base1_0287 [] base1_0287_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0287) (ok := base1_0287_leaf) (chunks := [(List.take 32 base1_0287_U), (List.take 32 (List.drop 32 base1_0287_U)), (List.take 32 (List.drop 64 base1_0287_U)), (List.take 32 (List.drop 96 base1_0287_U))]) base1_0287_ok rfl ?_ base1_0287_leafM_ok ?_ base1_0287_rest
  · rw [base1_0287_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0287_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0287_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0287_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0287_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 288. A private group may be empty. -/
def base1_0288 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 4}, {3, 5}, {4, 5}, {0, 1, 5}],
   [8, 4, 4, 4, 4, 1, 0, 1, 2, 2, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0288_nz : NeZero base1_0288.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0288_U : List (Fin base1_0288.n × Fin base1_0288.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (8 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (9 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (11 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (8 : Fin 12)), ((4 : Fin 12), (10 : Fin 12)), ((4 : Fin 12), (11 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (9 : Fin 12)), ((5 : Fin 12), (11 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (10 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (2 : Fin 12)), ((8 : Fin 12), (4 : Fin 12)), ((8 : Fin 12), (6 : Fin 12)), ((8 : Fin 12), (7 : Fin 12)), ((8 : Fin 12), (9 : Fin 12)), ((8 : Fin 12), (11 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (3 : Fin 12)), ((9 : Fin 12), (5 : Fin 12)), ((9 : Fin 12), (7 : Fin 12)), ((9 : Fin 12), (8 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (4 : Fin 12)), ((10 : Fin 12), (7 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (3 : Fin 12)), ((11 : Fin 12), (4 : Fin 12)), ((11 : Fin 12), (5 : Fin 12)), ((11 : Fin 12), (8 : Fin 12))]

theorem base1_0288_unknowns : base1_0288.unknownList = base1_0288_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0288_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 3 5), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3]), 1), (.pos (.impossibleFloor {0, 3} [0, 1, 4]), 1),
    (.pos (.impossibleFloor {1, 2} [0, 2, 3]), 1), (.pos (.impossibleFloor {1, 3} [0, 2, 4]), 1), (.pos (.impossibleFloor {2, 3} [0, 3, 4]), 1),
    (.pos (.floor {2, 4} [0, 3, 5, 8]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.impossibleFloor {0, 1, 3} [0, 1, 2, 4, 7]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.sees 0 5 [6, 9, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0288_leafM : List (List ℕ) :=
  [[], [], [17], [], [], [], [], [], [], [297], [], [], [], [], [], [3648]]

/-- The masks are those of the entries. -/
theorem base1_0288_leafM_ok : base1_0288_leafM = base1_0288_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_0288_plainE : base1_0288.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0288_inj : Function.Injective base1_0288.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0288_ok : Leaf.okPart base1_0288 [] base1_0288_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0288_chunk0 : Leaf.unkPartM base1_0288_leaf base1_0288_leafM (List.take 32 base1_0288_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0288_chunk1 : Leaf.unkPartM base1_0288_leaf base1_0288_leafM (List.take 32 (List.drop 32 base1_0288_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0288_chunk2 : Leaf.unkPartM base1_0288_leaf base1_0288_leafM (List.take 32 (List.drop 64 base1_0288_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0288_chunk3 : Leaf.unkPartM base1_0288_leaf base1_0288_leafM (List.take 32 (List.drop 96 base1_0288_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0288_rest : Leaf.restPart base1_0288 base1_0288_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0288_checked : Leaf.check base1_0288 [] base1_0288_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0288) (ok := base1_0288_leaf) (chunks := [(List.take 32 base1_0288_U), (List.take 32 (List.drop 32 base1_0288_U)), (List.take 32 (List.drop 64 base1_0288_U)), (List.take 32 (List.drop 96 base1_0288_U))]) base1_0288_ok rfl ?_ base1_0288_leafM_ok ?_ base1_0288_rest
  · rw [base1_0288_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0288_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0288_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0288_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0288_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 289. A private group may be empty. -/
def base1_0289 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 5}],
   [8, 4, 4, 4, 3, 2, 0, 1, 1, 1, 1, 2, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0289_nz : NeZero base1_0289.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0289_U : List (Fin base1_0289.n × Fin base1_0289.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (10 : Fin 14))]

theorem base1_0289_unknowns : base1_0289.unknownList = base1_0289_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0289_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3]), 1), (.pos (.impossibleFloor {1, 2} [0, 2, 3]), 1),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 3 5), 1),
    (.pos (.sees 0 5 [6, 9, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0289_leafM : List (List ℕ) :=
  [[], [17], [33], [], [], [], [], [], [], [], [], [], [14912]]

/-- The masks are those of the entries. -/
theorem base1_0289_leafM_ok : base1_0289_leafM = base1_0289_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_0289_plainE : base1_0289.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0289_inj : Function.Injective base1_0289.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0289_ok : Leaf.okPart base1_0289 [] base1_0289_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0289_chunk0 : Leaf.unkPartM base1_0289_leaf base1_0289_leafM (List.take 32 base1_0289_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0289_chunk1 : Leaf.unkPartM base1_0289_leaf base1_0289_leafM (List.take 32 (List.drop 32 base1_0289_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0289_chunk2 : Leaf.unkPartM base1_0289_leaf base1_0289_leafM (List.take 32 (List.drop 64 base1_0289_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0289_chunk3 : Leaf.unkPartM base1_0289_leaf base1_0289_leafM (List.take 32 (List.drop 96 base1_0289_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0289_chunk4 : Leaf.unkPartM base1_0289_leaf base1_0289_leafM (List.take 32 (List.drop 128 base1_0289_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0289_rest : Leaf.restPart base1_0289 base1_0289_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0289_checked : Leaf.check base1_0289 [] base1_0289_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0289) (ok := base1_0289_leaf) (chunks := [(List.take 32 base1_0289_U), (List.take 32 (List.drop 32 base1_0289_U)), (List.take 32 (List.drop 64 base1_0289_U)), (List.take 32 (List.drop 96 base1_0289_U)), (List.take 32 (List.drop 128 base1_0289_U))]) base1_0289_ok rfl ?_ base1_0289_leafM_ok ?_ base1_0289_rest
  · rw [base1_0289_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0289_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0289_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0289_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0289_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0289_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 290. A private group may be empty. -/
def base1_0290 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 5}],
   [8, 4, 4, 4, 4, 1, 0, 1, 1, 1, 1, 1, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0290_nz : NeZero base1_0290.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0290_U : List (Fin base1_0290.n × Fin base1_0290.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (10 : Fin 14))]

theorem base1_0290_unknowns : base1_0290.unknownList = base1_0290_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0290_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {2} [0, 3]), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3]), 1), (.pos (.impossibleFloor {0, 3} [0, 1, 4]), 1),
    (.pos (.impossibleFloor {1, 2} [0, 2, 3]), 1), (.pos (.impossibleFloor {1, 3} [0, 2, 4]), 1), (.pos (.impossibleFloor {2, 3} [0, 3, 4]), 1),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.impossibleFloor {0, 1, 3} [0, 1, 2, 4, 7]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.sees 0 5 [6, 9, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0290_leafM : List (List ℕ) :=
  [[], [9], [17], [], [], [], [], [], [], [], [], [], [], [], [14912]]

/-- The masks are those of the entries. -/
theorem base1_0290_leafM_ok : base1_0290_leafM = base1_0290_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_0290_plainE : base1_0290.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0290_inj : Function.Injective base1_0290.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0290_ok : Leaf.okPart base1_0290 [] base1_0290_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0290_chunk0 : Leaf.unkPartM base1_0290_leaf base1_0290_leafM (List.take 32 base1_0290_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0290_chunk1 : Leaf.unkPartM base1_0290_leaf base1_0290_leafM (List.take 32 (List.drop 32 base1_0290_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0290_chunk2 : Leaf.unkPartM base1_0290_leaf base1_0290_leafM (List.take 32 (List.drop 64 base1_0290_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0290_chunk3 : Leaf.unkPartM base1_0290_leaf base1_0290_leafM (List.take 32 (List.drop 96 base1_0290_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0290_chunk4 : Leaf.unkPartM base1_0290_leaf base1_0290_leafM (List.take 32 (List.drop 128 base1_0290_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0290_rest : Leaf.restPart base1_0290 base1_0290_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0290_checked : Leaf.check base1_0290 [] base1_0290_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0290) (ok := base1_0290_leaf) (chunks := [(List.take 32 base1_0290_U), (List.take 32 (List.drop 32 base1_0290_U)), (List.take 32 (List.drop 64 base1_0290_U)), (List.take 32 (List.drop 96 base1_0290_U)), (List.take 32 (List.drop 128 base1_0290_U))]) base1_0290_ok rfl ?_ base1_0290_leafM_ok ?_ base1_0290_rest
  · rw [base1_0290_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0290_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0290_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0290_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0290_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0290_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 291. A private group may be empty. -/
def base1_0291 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 5}],
   [8, 4, 4, 4, 2, 2, 1, 1, 2, 3, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0291_nz : NeZero base1_0291.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0291_U : List (Fin base1_0291.n × Fin base1_0291.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (9 : Fin 13))]

theorem base1_0291_unknowns : base1_0291.unknownList = base1_0291_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0291_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 4 5), 1), (.pos (.floor {1} [0, 2]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3]), 1), (.pos (.impossibleFloor {1, 2} [0, 2, 3]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 9]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.sees 0 5 [6, 8, 10, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0291_leafM : List (List ℕ) :=
  [[], [], [5], [], [], [], [561], [], [], [], [], [7488]]

/-- The masks are those of the entries. -/
theorem base1_0291_leafM_ok : base1_0291_leafM = base1_0291_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_0291_plainE : base1_0291.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0291_inj : Function.Injective base1_0291.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0291_ok : Leaf.okPart base1_0291 [] base1_0291_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0291_chunk0 : Leaf.unkPartM base1_0291_leaf base1_0291_leafM (List.take 32 base1_0291_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0291_chunk1 : Leaf.unkPartM base1_0291_leaf base1_0291_leafM (List.take 32 (List.drop 32 base1_0291_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0291_chunk2 : Leaf.unkPartM base1_0291_leaf base1_0291_leafM (List.take 32 (List.drop 64 base1_0291_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0291_chunk3 : Leaf.unkPartM base1_0291_leaf base1_0291_leafM (List.take 32 (List.drop 96 base1_0291_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0291_rest : Leaf.restPart base1_0291 base1_0291_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0291_checked : Leaf.check base1_0291 [] base1_0291_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0291) (ok := base1_0291_leaf) (chunks := [(List.take 32 base1_0291_U), (List.take 32 (List.drop 32 base1_0291_U)), (List.take 32 (List.drop 64 base1_0291_U)), (List.take 32 (List.drop 96 base1_0291_U))]) base1_0291_ok rfl ?_ base1_0291_leafM_ok ?_ base1_0291_rest
  · rw [base1_0291_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0291_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0291_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0291_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0291_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 292. A private group may be empty. -/
def base1_0292 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 5}],
   [8, 4, 4, 4, 3, 2, 0, 1, 2, 2, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0292_nz : NeZero base1_0292.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0292_U : List (Fin base1_0292.n × Fin base1_0292.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (9 : Fin 13))]

theorem base1_0292_unknowns : base1_0292.unknownList = base1_0292_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0292_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 4 5), 1), (.pos (.floor {0} [0, 1]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3]), 1), (.pos (.impossibleFloor {1, 2} [0, 2, 3]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 9]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.sees 0 5 [6, 8, 10, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0292_leafM : List (List ℕ) :=
  [[], [], [3], [], [], [], [561], [], [], [], [], [7488]]

/-- The masks are those of the entries. -/
theorem base1_0292_leafM_ok : base1_0292_leafM = base1_0292_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_0292_plainE : base1_0292.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0292_inj : Function.Injective base1_0292.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0292_ok : Leaf.okPart base1_0292 [] base1_0292_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0292_chunk0 : Leaf.unkPartM base1_0292_leaf base1_0292_leafM (List.take 32 base1_0292_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0292_chunk1 : Leaf.unkPartM base1_0292_leaf base1_0292_leafM (List.take 32 (List.drop 32 base1_0292_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0292_chunk2 : Leaf.unkPartM base1_0292_leaf base1_0292_leafM (List.take 32 (List.drop 64 base1_0292_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0292_chunk3 : Leaf.unkPartM base1_0292_leaf base1_0292_leafM (List.take 32 (List.drop 96 base1_0292_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0292_rest : Leaf.restPart base1_0292 base1_0292_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0292_checked : Leaf.check base1_0292 [] base1_0292_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0292) (ok := base1_0292_leaf) (chunks := [(List.take 32 base1_0292_U), (List.take 32 (List.drop 32 base1_0292_U)), (List.take 32 (List.drop 64 base1_0292_U)), (List.take 32 (List.drop 96 base1_0292_U))]) base1_0292_ok rfl ?_ base1_0292_leafM_ok ?_ base1_0292_rest
  · rw [base1_0292_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0292_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0292_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0292_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0292_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 293. A private group may be empty. -/
def base1_0293 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {4, 5}, {2, 3, 5}],
   [8, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0293_nz : NeZero base1_0293.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0293_U : List (Fin base1_0293.n × Fin base1_0293.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base1_0293_unknowns : base1_0293.unknownList = base1_0293_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0293_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 1), 2), (.pos (.cap 2), 2),
    (.pos (.cap 7), 2), (.pos (.paircap 5 6), 2), (.pos (.impossibleFloor {4, 5} [0, 5, 6, 12]), 3),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8, 10]), 2), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 9, 11]), 2), (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 12]), 1),
    (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 12]), 1), (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.pair 1 5 (none : Option (Fin 14))), 1), (.pos (.pair 2 5 (none : Option (Fin 14))), 1), (.pos (.sees 0 2 [3, 8, 10, 13]), 1),
    (.pos (.sees 0 3 [4, 9, 11, 13]), 1), (.pos (.sees 0 5 [6, 12, 13]), 1), (.pos (.sees 1 5 [6, 12, 13]), 1),
    (.pos (.sees 2 5 [6, 12, 13]), 1), (.pos (.sees 7 4 [5, 12]), 2), (.pos (.sees 13 0 [1, 7, 8, 9]), 1),
    (.pos (.sees 13 1 [2, 7, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0293_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [1423], [2711], [4195], [4197], [], [], [], [], [9480], [10768], [12352], [12352], [12352], [4128], [898], [3204]]

/-- The masks are those of the entries. -/
theorem base1_0293_leafM_ok : base1_0293_leafM = base1_0293_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_0293_plainE : base1_0293.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0293_inj : Function.Injective base1_0293.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0293_ok : Leaf.okPart base1_0293 [] base1_0293_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0293_chunk0 : Leaf.unkPartM base1_0293_leaf base1_0293_leafM (List.take 32 base1_0293_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0293_chunk1 : Leaf.unkPartM base1_0293_leaf base1_0293_leafM (List.take 32 (List.drop 32 base1_0293_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0293_chunk2 : Leaf.unkPartM base1_0293_leaf base1_0293_leafM (List.take 32 (List.drop 64 base1_0293_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0293_chunk3 : Leaf.unkPartM base1_0293_leaf base1_0293_leafM (List.take 32 (List.drop 96 base1_0293_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0293_rest : Leaf.restPart base1_0293 base1_0293_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0293_checked : Leaf.check base1_0293 [] base1_0293_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0293) (ok := base1_0293_leaf) (chunks := [(List.take 32 base1_0293_U), (List.take 32 (List.drop 32 base1_0293_U)), (List.take 32 (List.drop 64 base1_0293_U)), (List.take 32 (List.drop 96 base1_0293_U))]) base1_0293_ok rfl ?_ base1_0293_leafM_ok ?_ base1_0293_rest
  · rw [base1_0293_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0293_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0293_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0293_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0293_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 294. A private group may be empty. -/
def base1_0294 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {3, 5}, {4, 5}, {2, 4, 5}],
   [8, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0294_nz : NeZero base1_0294.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0294_U : List (Fin base1_0294.n × Fin base1_0294.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (14 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (11 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (11 : Fin 15))]

theorem base1_0294_unknowns : base1_0294.unknownList = base1_0294_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0294_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 7), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8, 10]), 1), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 9, 11]), 1),
    (.pos (.contact 0 5), 1), (.pos (.pair 1 5 (none : Option (Fin 15))), 1), (.pos (.pair 2 5 (none : Option (Fin 15))), 1),
    (.pos (.sees 0 5 [6, 12, 13, 14]), 1), (.pos (.sees 1 5 [6, 12, 13, 14]), 1), (.pos (.sees 2 5 [6, 12, 13, 14]), 1),
    (.pos (.sees 7 4 [5, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0294_leafM : List (List ℕ) :=
  [[], [], [], [], [1423], [2711], [], [], [], [28736], [28736], [28736], [24608]]

/-- The masks are those of the entries. -/
theorem base1_0294_leafM_ok : base1_0294_leafM = base1_0294_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_0294_plainE : base1_0294.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0294_inj : Function.Injective base1_0294.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0294_ok : Leaf.okPart base1_0294 [] base1_0294_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0294_chunk0 : Leaf.unkPartM base1_0294_leaf base1_0294_leafM (List.take 32 base1_0294_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0294_chunk1 : Leaf.unkPartM base1_0294_leaf base1_0294_leafM (List.take 32 (List.drop 32 base1_0294_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0294_chunk2 : Leaf.unkPartM base1_0294_leaf base1_0294_leafM (List.take 32 (List.drop 64 base1_0294_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0294_chunk3 : Leaf.unkPartM base1_0294_leaf base1_0294_leafM (List.take 32 (List.drop 96 base1_0294_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0294_chunk4 : Leaf.unkPartM base1_0294_leaf base1_0294_leafM (List.take 32 (List.drop 128 base1_0294_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0294_rest : Leaf.restPart base1_0294 base1_0294_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0294_checked : Leaf.check base1_0294 [] base1_0294_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0294) (ok := base1_0294_leaf) (chunks := [(List.take 32 base1_0294_U), (List.take 32 (List.drop 32 base1_0294_U)), (List.take 32 (List.drop 64 base1_0294_U)), (List.take 32 (List.drop 96 base1_0294_U)), (List.take 32 (List.drop 128 base1_0294_U))]) base1_0294_ok rfl ?_ base1_0294_leafM_ok ?_ base1_0294_rest
  · rw [base1_0294_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0294_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0294_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0294_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0294_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0294_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 295. A private group may be empty. -/
def base1_0295 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {2, 5}, {3, 5}, {4, 5}, {1, 3, 4}],
   [8, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0295_nz : NeZero base1_0295.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0295_U : List (Fin base1_0295.n × Fin base1_0295.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (14 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (14 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (6 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (11 : Fin 15))]

theorem base1_0295_unknowns : base1_0295.unknownList = base1_0295_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0295_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.total), 1), (.pos (.cap 0), 4), (.pos (.cap 1), 1),
    (.pos (.cap 2), 1), (.pos (.cap 3), 1), (.pos (.cap 4), 1),
    (.pos (.cap 5), 1), (.pos (.cap 6), 2), (.pos (.cap 11), 1),
    (.pos (.cap 12), 1), (.pos (.cap 13), 1), (.pos (.paircap 8 14), 1),
    (.pos (.paircap 9 10), 1), (.pos (.floor {0, 1} [0, 1, 2, 7]), 1), (.pos (.floor {0, 2} [0, 1, 3, 8]), 1),
    (.pos (.floor {0, 3} [0, 1, 4, 9]), 1), (.pos (.floor {1, 2} [0, 2, 3, 10]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 12]), 1),
    (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 11, 13]), 1), (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 12, 13, 14]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 4), 1), (.pos (.contact 0 5), 2), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.nosilent 0 8 1 3), 2), (.pos (.nosilent 0 9 1 4), 2), (.pos (.pair 1 5 (none : Option (Fin 15))), 1),
    (.pos (.nosilent 0 10 2 3), 1), (.pos (.pair 2 6 (none : Option (Fin 15))), 1), (.pos (.sees 0 1 [2, 7, 10, 14]), 1),
    (.pos (.sees 0 5 [6, 11, 12, 13]), 2), (.pos (.sees 1 5 [6, 11, 12, 13]), 1), (.pos (.sees 6 0 [1, 7, 8, 9]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0295_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [135], [267], [531], [1037], [6233], [10345], [28789], [], [], [], [], [], [], [], [], [], [17540], [14400], [14400], [898]]

/-- The masks are those of the entries. -/
theorem base1_0295_leafM_ok : base1_0295_leafM = base1_0295_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_0295_plainE : base1_0295.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0295_inj : Function.Injective base1_0295.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0295_ok : Leaf.okPart base1_0295 [] base1_0295_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0295_chunk0 : Leaf.unkPartM base1_0295_leaf base1_0295_leafM (List.take 32 base1_0295_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0295_chunk1 : Leaf.unkPartM base1_0295_leaf base1_0295_leafM (List.take 32 (List.drop 32 base1_0295_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0295_chunk2 : Leaf.unkPartM base1_0295_leaf base1_0295_leafM (List.take 32 (List.drop 64 base1_0295_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0295_chunk3 : Leaf.unkPartM base1_0295_leaf base1_0295_leafM (List.take 32 (List.drop 96 base1_0295_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0295_chunk4 : Leaf.unkPartM base1_0295_leaf base1_0295_leafM (List.take 32 (List.drop 128 base1_0295_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0295_rest : Leaf.restPart base1_0295 base1_0295_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0295_checked : Leaf.check base1_0295 [] base1_0295_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0295) (ok := base1_0295_leaf) (chunks := [(List.take 32 base1_0295_U), (List.take 32 (List.drop 32 base1_0295_U)), (List.take 32 (List.drop 64 base1_0295_U)), (List.take 32 (List.drop 96 base1_0295_U)), (List.take 32 (List.drop 128 base1_0295_U))]) base1_0295_ok rfl ?_ base1_0295_leafM_ok ?_ base1_0295_rest
  · rw [base1_0295_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0295_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0295_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0295_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0295_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0295_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 296. A private group may be empty. -/
def base1_0296 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {2, 4}, {3, 5}, {4, 5}, {1, 3, 5}],
   [8, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0296_nz : NeZero base1_0296.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0296_U : List (Fin base1_0296.n × Fin base1_0296.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (14 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (12 : Fin 15)), ((11 : Fin 15), (14 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (11 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (5 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (11 : Fin 15))]

theorem base1_0296_unknowns : base1_0296.unknownList = base1_0296_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0296_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 1), 2), (.pos (.cap 3), 2),
    (.pos (.cap 8), 1), (.pos (.paircap 2 8), 1), (.pos (.floor {0, 3} [0, 1, 4, 9]), 1),
    (.pos (.floor {2, 4} [0, 3, 5, 11]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8, 10]), 2), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 8, 9]), 1),
    (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 8, 11]), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 4), 1),
    (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 9 1 4), 1),
    (.pos (.pair 1 5 (none : Option (Fin 15))), 1), (.pos (.nosilent 0 10 2 3), 1), (.pos (.pair 3 4 (none : Option (Fin 15))), 1),
    (.pos (.nosilent 0 11 3 5), 1), (.pos (.sees 0 5 [6, 12, 13, 14]), 3), (.pos (.sees 1 5 [6, 12, 13, 14]), 2),
    (.pos (.sees 3 5 [6, 12, 13, 14]), 2), (.pos (.sees 8 5 [6, 12, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0296_leafM : List (List ℕ) :=
  [[], [], [], [], [], [531], [2089], [1423], [795], [2347], [], [], [], [], [], [], [], [], [], [28736], [28736], [28736], [28736]]

/-- The masks are those of the entries. -/
theorem base1_0296_leafM_ok : base1_0296_leafM = base1_0296_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_0296_plainE : base1_0296.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0296_inj : Function.Injective base1_0296.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0296_ok : Leaf.okPart base1_0296 [] base1_0296_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0296_chunk0 : Leaf.unkPartM base1_0296_leaf base1_0296_leafM (List.take 32 base1_0296_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0296_chunk1 : Leaf.unkPartM base1_0296_leaf base1_0296_leafM (List.take 32 (List.drop 32 base1_0296_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0296_chunk2 : Leaf.unkPartM base1_0296_leaf base1_0296_leafM (List.take 32 (List.drop 64 base1_0296_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0296_chunk3 : Leaf.unkPartM base1_0296_leaf base1_0296_leafM (List.take 32 (List.drop 96 base1_0296_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0296_chunk4 : Leaf.unkPartM base1_0296_leaf base1_0296_leafM (List.take 32 (List.drop 128 base1_0296_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0296_rest : Leaf.restPart base1_0296 base1_0296_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0296_checked : Leaf.check base1_0296 [] base1_0296_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0296) (ok := base1_0296_leaf) (chunks := [(List.take 32 base1_0296_U), (List.take 32 (List.drop 32 base1_0296_U)), (List.take 32 (List.drop 64 base1_0296_U)), (List.take 32 (List.drop 96 base1_0296_U)), (List.take 32 (List.drop 128 base1_0296_U))]) base1_0296_ok rfl ?_ base1_0296_leafM_ok ?_ base1_0296_rest
  · rw [base1_0296_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0296_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0296_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0296_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0296_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0296_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 297. A private group may be empty. -/
def base1_0297 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {2, 5}, {3, 4}, {4, 5}, {1, 3, 5}],
   [8, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0297_nz : NeZero base1_0297.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0297_U : List (Fin base1_0297.n × Fin base1_0297.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (14 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (12 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (6 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (11 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (5 : Fin 15)), ((14 : Fin 15), (8 : Fin 15))]

theorem base1_0297_unknowns : base1_0297.unknownList = base1_0297_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0297_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 3), 1), (.pos (.cap 5), 1), (.pos (.floor {0, 1} [0, 1, 2, 7]), 1),
    (.pos (.floor {1, 2} [0, 2, 3, 10]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8, 10]), 1), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 8]), 1),
    (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 9, 12]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 11, 13]), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 4), 1), (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.nosilent 0 8 1 3), 1), (.pos (.nosilent 0 9 1 4), 1), (.pos (.nosilent 0 10 2 3), 1),
    (.pos (.pair 2 5 (none : Option (Fin 15))), 1), (.pos (.nosilent 0 12 4 5), 1), (.pos (.sees 0 3 [4, 9, 12, 14]), 1),
    (.pos (.sees 0 5 [6, 11, 13, 14]), 2), (.pos (.sees 1 5 [6, 11, 13, 14]), 1), (.pos (.sees 2 3 [4, 9, 12, 14]), 1),
    (.pos (.sees 2 5 [6, 11, 13, 14]), 1), (.pos (.sees 3 3 [4, 9, 12, 14]), 1), (.pos (.sees 5 1 [2, 7, 10, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0297_leafM : List (List ℕ) :=
  [[], [], [], [], [], [135], [1037], [1423], [299], [4659], [10345], [], [], [], [], [], [], [], [], [], [21008], [26688], [26688], [21008], [26688], [21008], [17540]]

/-- The masks are those of the entries. -/
theorem base1_0297_leafM_ok : base1_0297_leafM = base1_0297_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_0297_plainE : base1_0297.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0297_inj : Function.Injective base1_0297.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0297_ok : Leaf.okPart base1_0297 [] base1_0297_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0297_chunk0 : Leaf.unkPartM base1_0297_leaf base1_0297_leafM (List.take 32 base1_0297_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0297_chunk1 : Leaf.unkPartM base1_0297_leaf base1_0297_leafM (List.take 32 (List.drop 32 base1_0297_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0297_chunk2 : Leaf.unkPartM base1_0297_leaf base1_0297_leafM (List.take 32 (List.drop 64 base1_0297_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0297_chunk3 : Leaf.unkPartM base1_0297_leaf base1_0297_leafM (List.take 32 (List.drop 96 base1_0297_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0297_chunk4 : Leaf.unkPartM base1_0297_leaf base1_0297_leafM (List.take 32 (List.drop 128 base1_0297_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0297_rest : Leaf.restPart base1_0297 base1_0297_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0297_checked : Leaf.check base1_0297 [] base1_0297_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0297) (ok := base1_0297_leaf) (chunks := [(List.take 32 base1_0297_U), (List.take 32 (List.drop 32 base1_0297_U)), (List.take 32 (List.drop 64 base1_0297_U)), (List.take 32 (List.drop 96 base1_0297_U)), (List.take 32 (List.drop 128 base1_0297_U))]) base1_0297_ok rfl ?_ base1_0297_leafM_ok ?_ base1_0297_rest
  · rw [base1_0297_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0297_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0297_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0297_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0297_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0297_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 298. A private group may be empty. -/
def base1_0298 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 4}, {2, 5}, {3, 5}, {4, 5}, {3, 4, 5}],
   [8, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0298_nz : NeZero base1_0298.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0298_U : List (Fin base1_0298.n × Fin base1_0298.n) :=
  [((0 : Fin 16), (0 : Fin 16)), ((0 : Fin 16), (1 : Fin 16)), ((0 : Fin 16), (2 : Fin 16)), ((0 : Fin 16), (3 : Fin 16)), ((0 : Fin 16), (4 : Fin 16)), ((0 : Fin 16), (5 : Fin 16)), ((0 : Fin 16), (6 : Fin 16)), ((0 : Fin 16), (7 : Fin 16)), ((0 : Fin 16), (8 : Fin 16)), ((0 : Fin 16), (9 : Fin 16)), ((0 : Fin 16), (10 : Fin 16)), ((0 : Fin 16), (11 : Fin 16)), ((0 : Fin 16), (12 : Fin 16)), ((0 : Fin 16), (13 : Fin 16)), ((0 : Fin 16), (14 : Fin 16)), ((0 : Fin 16), (15 : Fin 16)), ((1 : Fin 16), (0 : Fin 16)), ((1 : Fin 16), (2 : Fin 16)), ((1 : Fin 16), (3 : Fin 16)), ((1 : Fin 16), (4 : Fin 16)), ((1 : Fin 16), (5 : Fin 16)), ((1 : Fin 16), (6 : Fin 16)), ((1 : Fin 16), (10 : Fin 16)), ((1 : Fin 16), (11 : Fin 16)), ((1 : Fin 16), (12 : Fin 16)), ((1 : Fin 16), (13 : Fin 16)), ((1 : Fin 16), (14 : Fin 16)), ((1 : Fin 16), (15 : Fin 16)), ((2 : Fin 16), (0 : Fin 16)), ((2 : Fin 16), (1 : Fin 16)), ((2 : Fin 16), (3 : Fin 16)), ((2 : Fin 16), (4 : Fin 16)), ((2 : Fin 16), (5 : Fin 16)), ((2 : Fin 16), (6 : Fin 16)), ((2 : Fin 16), (8 : Fin 16)), ((2 : Fin 16), (9 : Fin 16)), ((2 : Fin 16), (12 : Fin 16)), ((2 : Fin 16), (13 : Fin 16)), ((2 : Fin 16), (14 : Fin 16)), ((2 : Fin 16), (15 : Fin 16)), ((3 : Fin 16), (0 : Fin 16)), ((3 : Fin 16), (1 : Fin 16)), ((3 : Fin 16), (2 : Fin 16)), ((3 : Fin 16), (4 : Fin 16)), ((3 : Fin 16), (5 : Fin 16)), ((3 : Fin 16), (6 : Fin 16)), ((3 : Fin 16), (7 : Fin 16)), ((3 : Fin 16), (9 : Fin 16)), ((3 : Fin 16), (11 : Fin 16)), ((3 : Fin 16), (13 : Fin 16)), ((3 : Fin 16), (14 : Fin 16)), ((3 : Fin 16), (15 : Fin 16)), ((4 : Fin 16), (0 : Fin 16)), ((4 : Fin 16), (1 : Fin 16)), ((4 : Fin 16), (2 : Fin 16)), ((4 : Fin 16), (3 : Fin 16)), ((4 : Fin 16), (5 : Fin 16)), ((4 : Fin 16), (6 : Fin 16)), ((4 : Fin 16), (7 : Fin 16)), ((4 : Fin 16), (8 : Fin 16)), ((4 : Fin 16), (10 : Fin 16)), ((4 : Fin 16), (11 : Fin 16)), ((4 : Fin 16), (12 : Fin 16)), ((4 : Fin 16), (14 : Fin 16)), ((5 : Fin 16), (0 : Fin 16)), ((5 : Fin 16), (1 : Fin 16)), ((5 : Fin 16), (2 : Fin 16)), ((5 : Fin 16), (3 : Fin 16)), ((5 : Fin 16), (4 : Fin 16)), ((5 : Fin 16), (6 : Fin 16)), ((5 : Fin 16), (7 : Fin 16)), ((5 : Fin 16), (8 : Fin 16)), ((5 : Fin 16), (9 : Fin 16)), ((5 : Fin 16), (10 : Fin 16)), ((5 : Fin 16), (12 : Fin 16)), ((5 : Fin 16), (13 : Fin 16)), ((6 : Fin 16), (0 : Fin 16)), ((6 : Fin 16), (1 : Fin 16)), ((6 : Fin 16), (2 : Fin 16)), ((6 : Fin 16), (3 : Fin 16)), ((6 : Fin 16), (4 : Fin 16)), ((6 : Fin 16), (5 : Fin 16)), ((6 : Fin 16), (7 : Fin 16)), ((6 : Fin 16), (8 : Fin 16)), ((6 : Fin 16), (9 : Fin 16)), ((6 : Fin 16), (10 : Fin 16)), ((6 : Fin 16), (11 : Fin 16)), ((7 : Fin 16), (0 : Fin 16)), ((7 : Fin 16), (3 : Fin 16)), ((7 : Fin 16), (4 : Fin 16)), ((7 : Fin 16), (5 : Fin 16)), ((7 : Fin 16), (6 : Fin 16)), ((7 : Fin 16), (12 : Fin 16)), ((7 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (14 : Fin 16)), ((7 : Fin 16), (15 : Fin 16)), ((8 : Fin 16), (0 : Fin 16)), ((8 : Fin 16), (2 : Fin 16)), ((8 : Fin 16), (4 : Fin 16)), ((8 : Fin 16), (5 : Fin 16)), ((8 : Fin 16), (6 : Fin 16)), ((8 : Fin 16), (11 : Fin 16)), ((8 : Fin 16), (13 : Fin 16)), ((8 : Fin 16), (14 : Fin 16)), ((8 : Fin 16), (15 : Fin 16)), ((9 : Fin 16), (0 : Fin 16)), ((9 : Fin 16), (2 : Fin 16)), ((9 : Fin 16), (3 : Fin 16)), ((9 : Fin 16), (5 : Fin 16)), ((9 : Fin 16), (6 : Fin 16)), ((9 : Fin 16), (10 : Fin 16)), ((9 : Fin 16), (11 : Fin 16)), ((9 : Fin 16), (12 : Fin 16)), ((9 : Fin 16), (14 : Fin 16)), ((10 : Fin 16), (0 : Fin 16)), ((10 : Fin 16), (1 : Fin 16)), ((10 : Fin 16), (4 : Fin 16)), ((10 : Fin 16), (5 : Fin 16)), ((10 : Fin 16), (6 : Fin 16)), ((10 : Fin 16), (9 : Fin 16)), ((10 : Fin 16), (13 : Fin 16)), ((10 : Fin 16), (14 : Fin 16)), ((10 : Fin 16), (15 : Fin 16)), ((11 : Fin 16), (0 : Fin 16)), ((11 : Fin 16), (1 : Fin 16)), ((11 : Fin 16), (3 : Fin 16)), ((11 : Fin 16), (4 : Fin 16)), ((11 : Fin 16), (6 : Fin 16)), ((11 : Fin 16), (8 : Fin 16)), ((11 : Fin 16), (9 : Fin 16)), ((11 : Fin 16), (12 : Fin 16)), ((11 : Fin 16), (13 : Fin 16)), ((12 : Fin 16), (0 : Fin 16)), ((12 : Fin 16), (1 : Fin 16)), ((12 : Fin 16), (2 : Fin 16)), ((12 : Fin 16), (4 : Fin 16)), ((12 : Fin 16), (5 : Fin 16)), ((12 : Fin 16), (7 : Fin 16)), ((12 : Fin 16), (9 : Fin 16)), ((12 : Fin 16), (11 : Fin 16)), ((13 : Fin 16), (0 : Fin 16)), ((13 : Fin 16), (1 : Fin 16)), ((13 : Fin 16), (2 : Fin 16)), ((13 : Fin 16), (3 : Fin 16)), ((13 : Fin 16), (5 : Fin 16)), ((13 : Fin 16), (7 : Fin 16)), ((13 : Fin 16), (8 : Fin 16)), ((13 : Fin 16), (10 : Fin 16)), ((13 : Fin 16), (11 : Fin 16)), ((14 : Fin 16), (0 : Fin 16)), ((14 : Fin 16), (1 : Fin 16)), ((14 : Fin 16), (2 : Fin 16)), ((14 : Fin 16), (3 : Fin 16)), ((14 : Fin 16), (4 : Fin 16)), ((14 : Fin 16), (7 : Fin 16)), ((14 : Fin 16), (8 : Fin 16)), ((14 : Fin 16), (9 : Fin 16)), ((14 : Fin 16), (10 : Fin 16)), ((15 : Fin 16), (0 : Fin 16)), ((15 : Fin 16), (1 : Fin 16)), ((15 : Fin 16), (2 : Fin 16)), ((15 : Fin 16), (3 : Fin 16)), ((15 : Fin 16), (7 : Fin 16)), ((15 : Fin 16), (8 : Fin 16)), ((15 : Fin 16), (10 : Fin 16))]

theorem base1_0298_unknowns : base1_0298.unknownList = base1_0298_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0298_leaf : List (Row 16 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 1), 2), (.pos (.cap 2), 2),
    (.pos (.cap 7), 1), (.pos (.paircap 3 7), 1), (.pos (.floor {0, 3} [0, 1, 4, 9]), 1),
    (.pos (.floor {1, 4} [0, 2, 5, 11]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8, 10]), 2), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 9]), 1),
    (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 11]), 1), (.pos (.contact 0 3), 1), (.pos (.contact 0 4), 1),
    (.pos (.contact 0 5), 1), (.pos (.nosilent 0 8 1 3), 1), (.pos (.nosilent 0 9 1 4), 1),
    (.pos (.pair 1 5 (none : Option (Fin 16))), 1), (.pos (.nosilent 0 10 2 3), 1), (.pos (.pair 2 4 (none : Option (Fin 16))), 1),
    (.pos (.nosilent 0 11 2 5), 1), (.pos (.sees 0 5 [6, 12, 13, 14, 15]), 3), (.pos (.sees 1 5 [6, 12, 13, 14, 15]), 2),
    (.pos (.sees 2 5 [6, 12, 13, 14, 15]), 2), (.pos (.sees 7 5 [6, 12, 13, 14, 15]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0298_leafM : List (List ℕ) :=
  [[], [], [], [], [], [531], [2085], [1423], [663], [2215], [], [], [], [], [], [], [], [], [], [61504], [61504], [61504], [61504]]

/-- The masks are those of the entries. -/
theorem base1_0298_leafM_ok : base1_0298_leafM = base1_0298_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_0298_plainE : base1_0298.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0298_inj : Function.Injective base1_0298.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0298_ok : Leaf.okPart base1_0298 [] base1_0298_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0298_chunk0 : Leaf.unkPartM base1_0298_leaf base1_0298_leafM (List.take 32 base1_0298_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0298_chunk1 : Leaf.unkPartM base1_0298_leaf base1_0298_leafM (List.take 32 (List.drop 32 base1_0298_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0298_chunk2 : Leaf.unkPartM base1_0298_leaf base1_0298_leafM (List.take 32 (List.drop 64 base1_0298_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0298_chunk3 : Leaf.unkPartM base1_0298_leaf base1_0298_leafM (List.take 32 (List.drop 96 base1_0298_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0298_chunk4 : Leaf.unkPartM base1_0298_leaf base1_0298_leafM (List.take 32 (List.drop 128 base1_0298_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 5. -/
theorem base1_0298_chunk5 : Leaf.unkPartM base1_0298_leaf base1_0298_leafM (List.take 32 (List.drop 160 base1_0298_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0298_rest : Leaf.restPart base1_0298 base1_0298_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0298_checked : Leaf.check base1_0298 [] base1_0298_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0298) (ok := base1_0298_leaf) (chunks := [(List.take 32 base1_0298_U), (List.take 32 (List.drop 32 base1_0298_U)), (List.take 32 (List.drop 64 base1_0298_U)), (List.take 32 (List.drop 96 base1_0298_U)), (List.take 32 (List.drop 128 base1_0298_U)), (List.take 32 (List.drop 160 base1_0298_U))]) base1_0298_ok rfl ?_ base1_0298_leafM_ok ?_ base1_0298_rest
  · rw [base1_0298_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0298_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0298_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0298_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0298_chunk3
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0298_chunk4
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0298_chunk5

/-- The labels, the sizes of their classes and the ordered edge total of
representative 299. A private group may be empty. -/
def base1_0299 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {1, 4, 5}],
   [8, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0299_nz : NeZero base1_0299.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0299_U : List (Fin base1_0299.n × Fin base1_0299.n) :=
  [((0 : Fin 16), (0 : Fin 16)), ((0 : Fin 16), (1 : Fin 16)), ((0 : Fin 16), (2 : Fin 16)), ((0 : Fin 16), (3 : Fin 16)), ((0 : Fin 16), (4 : Fin 16)), ((0 : Fin 16), (5 : Fin 16)), ((0 : Fin 16), (6 : Fin 16)), ((0 : Fin 16), (7 : Fin 16)), ((0 : Fin 16), (8 : Fin 16)), ((0 : Fin 16), (9 : Fin 16)), ((0 : Fin 16), (10 : Fin 16)), ((0 : Fin 16), (11 : Fin 16)), ((0 : Fin 16), (12 : Fin 16)), ((0 : Fin 16), (13 : Fin 16)), ((0 : Fin 16), (14 : Fin 16)), ((0 : Fin 16), (15 : Fin 16)), ((1 : Fin 16), (0 : Fin 16)), ((1 : Fin 16), (2 : Fin 16)), ((1 : Fin 16), (3 : Fin 16)), ((1 : Fin 16), (4 : Fin 16)), ((1 : Fin 16), (5 : Fin 16)), ((1 : Fin 16), (6 : Fin 16)), ((1 : Fin 16), (10 : Fin 16)), ((1 : Fin 16), (11 : Fin 16)), ((1 : Fin 16), (12 : Fin 16)), ((1 : Fin 16), (13 : Fin 16)), ((1 : Fin 16), (14 : Fin 16)), ((1 : Fin 16), (15 : Fin 16)), ((2 : Fin 16), (0 : Fin 16)), ((2 : Fin 16), (1 : Fin 16)), ((2 : Fin 16), (3 : Fin 16)), ((2 : Fin 16), (4 : Fin 16)), ((2 : Fin 16), (5 : Fin 16)), ((2 : Fin 16), (6 : Fin 16)), ((2 : Fin 16), (8 : Fin 16)), ((2 : Fin 16), (9 : Fin 16)), ((2 : Fin 16), (11 : Fin 16)), ((2 : Fin 16), (12 : Fin 16)), ((2 : Fin 16), (13 : Fin 16)), ((2 : Fin 16), (14 : Fin 16)), ((3 : Fin 16), (0 : Fin 16)), ((3 : Fin 16), (1 : Fin 16)), ((3 : Fin 16), (2 : Fin 16)), ((3 : Fin 16), (4 : Fin 16)), ((3 : Fin 16), (5 : Fin 16)), ((3 : Fin 16), (6 : Fin 16)), ((3 : Fin 16), (7 : Fin 16)), ((3 : Fin 16), (9 : Fin 16)), ((3 : Fin 16), (12 : Fin 16)), ((3 : Fin 16), (13 : Fin 16)), ((3 : Fin 16), (14 : Fin 16)), ((3 : Fin 16), (15 : Fin 16)), ((4 : Fin 16), (0 : Fin 16)), ((4 : Fin 16), (1 : Fin 16)), ((4 : Fin 16), (2 : Fin 16)), ((4 : Fin 16), (3 : Fin 16)), ((4 : Fin 16), (5 : Fin 16)), ((4 : Fin 16), (6 : Fin 16)), ((4 : Fin 16), (7 : Fin 16)), ((4 : Fin 16), (8 : Fin 16)), ((4 : Fin 16), (10 : Fin 16)), ((4 : Fin 16), (11 : Fin 16)), ((4 : Fin 16), (14 : Fin 16)), ((4 : Fin 16), (15 : Fin 16)), ((5 : Fin 16), (0 : Fin 16)), ((5 : Fin 16), (1 : Fin 16)), ((5 : Fin 16), (2 : Fin 16)), ((5 : Fin 16), (3 : Fin 16)), ((5 : Fin 16), (4 : Fin 16)), ((5 : Fin 16), (6 : Fin 16)), ((5 : Fin 16), (7 : Fin 16)), ((5 : Fin 16), (8 : Fin 16)), ((5 : Fin 16), (9 : Fin 16)), ((5 : Fin 16), (10 : Fin 16)), ((5 : Fin 16), (11 : Fin 16)), ((5 : Fin 16), (13 : Fin 16)), ((6 : Fin 16), (0 : Fin 16)), ((6 : Fin 16), (1 : Fin 16)), ((6 : Fin 16), (2 : Fin 16)), ((6 : Fin 16), (3 : Fin 16)), ((6 : Fin 16), (4 : Fin 16)), ((6 : Fin 16), (5 : Fin 16)), ((6 : Fin 16), (7 : Fin 16)), ((6 : Fin 16), (8 : Fin 16)), ((6 : Fin 16), (9 : Fin 16)), ((6 : Fin 16), (10 : Fin 16)), ((6 : Fin 16), (12 : Fin 16)), ((7 : Fin 16), (0 : Fin 16)), ((7 : Fin 16), (3 : Fin 16)), ((7 : Fin 16), (4 : Fin 16)), ((7 : Fin 16), (5 : Fin 16)), ((7 : Fin 16), (6 : Fin 16)), ((7 : Fin 16), (11 : Fin 16)), ((7 : Fin 16), (12 : Fin 16)), ((7 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (14 : Fin 16)), ((8 : Fin 16), (0 : Fin 16)), ((8 : Fin 16), (2 : Fin 16)), ((8 : Fin 16), (4 : Fin 16)), ((8 : Fin 16), (5 : Fin 16)), ((8 : Fin 16), (6 : Fin 16)), ((8 : Fin 16), (12 : Fin 16)), ((8 : Fin 16), (13 : Fin 16)), ((8 : Fin 16), (14 : Fin 16)), ((8 : Fin 16), (15 : Fin 16)), ((9 : Fin 16), (0 : Fin 16)), ((9 : Fin 16), (2 : Fin 16)), ((9 : Fin 16), (3 : Fin 16)), ((9 : Fin 16), (5 : Fin 16)), ((9 : Fin 16), (6 : Fin 16)), ((9 : Fin 16), (10 : Fin 16)), ((9 : Fin 16), (11 : Fin 16)), ((9 : Fin 16), (14 : Fin 16)), ((9 : Fin 16), (15 : Fin 16)), ((10 : Fin 16), (0 : Fin 16)), ((10 : Fin 16), (1 : Fin 16)), ((10 : Fin 16), (4 : Fin 16)), ((10 : Fin 16), (5 : Fin 16)), ((10 : Fin 16), (6 : Fin 16)), ((10 : Fin 16), (9 : Fin 16)), ((10 : Fin 16), (12 : Fin 16)), ((10 : Fin 16), (13 : Fin 16)), ((10 : Fin 16), (14 : Fin 16)), ((11 : Fin 16), (0 : Fin 16)), ((11 : Fin 16), (1 : Fin 16)), ((11 : Fin 16), (2 : Fin 16)), ((11 : Fin 16), (4 : Fin 16)), ((11 : Fin 16), (5 : Fin 16)), ((11 : Fin 16), (7 : Fin 16)), ((11 : Fin 16), (9 : Fin 16)), ((11 : Fin 16), (12 : Fin 16)), ((12 : Fin 16), (0 : Fin 16)), ((12 : Fin 16), (1 : Fin 16)), ((12 : Fin 16), (2 : Fin 16)), ((12 : Fin 16), (3 : Fin 16)), ((12 : Fin 16), (6 : Fin 16)), ((12 : Fin 16), (7 : Fin 16)), ((12 : Fin 16), (8 : Fin 16)), ((12 : Fin 16), (10 : Fin 16)), ((12 : Fin 16), (11 : Fin 16)), ((13 : Fin 16), (0 : Fin 16)), ((13 : Fin 16), (1 : Fin 16)), ((13 : Fin 16), (2 : Fin 16)), ((13 : Fin 16), (3 : Fin 16)), ((13 : Fin 16), (5 : Fin 16)), ((13 : Fin 16), (7 : Fin 16)), ((13 : Fin 16), (8 : Fin 16)), ((13 : Fin 16), (10 : Fin 16)), ((14 : Fin 16), (0 : Fin 16)), ((14 : Fin 16), (1 : Fin 16)), ((14 : Fin 16), (2 : Fin 16)), ((14 : Fin 16), (3 : Fin 16)), ((14 : Fin 16), (4 : Fin 16)), ((14 : Fin 16), (7 : Fin 16)), ((14 : Fin 16), (8 : Fin 16)), ((14 : Fin 16), (9 : Fin 16)), ((14 : Fin 16), (10 : Fin 16)), ((15 : Fin 16), (0 : Fin 16)), ((15 : Fin 16), (1 : Fin 16)), ((15 : Fin 16), (3 : Fin 16)), ((15 : Fin 16), (4 : Fin 16)), ((15 : Fin 16), (8 : Fin 16)), ((15 : Fin 16), (9 : Fin 16))]

theorem base1_0299_unknowns : base1_0299.unknownList = base1_0299_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0299_leaf : List (Row 16 × ℤ) :=
  [
    (.pos (.cap 0), 13), (.pos (.cap 1), 6), (.pos (.cap 2), 2),
    (.pos (.cap 3), 2), (.pos (.cap 4), 1), (.pos (.cap 5), 1),
    (.pos (.cap 6), 1), (.pos (.paircap 10 14), 1), (.pos (.floor {0, 1} [0, 1, 2, 7]), 5),
    (.pos (.floor {0, 2} [0, 1, 3, 8]), 5), (.pos (.floor {0, 3} [0, 1, 4, 9]), 5), (.pos (.floor {1, 2} [0, 2, 3, 10]), 1),
    (.pos (.floor {1, 4} [0, 2, 5]), 1), (.pos (.floor {2, 4} [0, 3, 5]), 1), (.pos (.floor {3, 4} [0, 4, 5, 12]), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8, 10]), 2), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 9]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 8, 9]), 1),
    (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 13]), 1), (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 10, 11, 14, 15]), 1), (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 12, 13, 14, 15]), 1),
    (.pos (.contact 0 2), 3), (.pos (.contact 0 3), 3), (.pos (.contact 0 4), 4),
    (.pos (.contact 0 5), 9), (.pos (.nosilent 0 7 1 2), 5), (.pos (.nosilent 0 8 1 3), 5),
    (.pos (.nosilent 0 9 1 4), 6), (.pos (.pair 1 5 (none : Option (Fin 16))), 6), (.pos (.nosilent 0 10 2 3), 9),
    (.pos (.pair 2 6 (none : Option (Fin 16))), 1), (.pos (.pair 3 6 (some 11 : Option (Fin 16))), 1), (.pos (.nosilent 0 12 4 5), 11),
    (.pos (.sees 0 5 [6, 11, 13, 14, 15]), 11), (.pos (.sees 1 5 [6, 11, 13, 14, 15]), 6), (.pos (.sees 2 3 [4, 9, 12, 13]), 1),
    (.pos (.sees 3 3 [4, 9, 12, 13]), 1), (.pos (.sees 3 4 [5, 12, 14, 15]), 1), (.pos (.sees 5 0 [1, 7, 8, 9]), 1),
    (.pos (.sees 6 0 [1, 7, 8, 9]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0299_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [135], [267], [531], [1037], [37], [41], [4145], [1423], [663], [795], [10329], [52333], [61557], [], [], [], [], [], [], [], [], [], [], [], [], [59456], [59456], [12816], [12816], [53280], [898], [898]]

/-- The masks are those of the entries. -/
theorem base1_0299_leafM_ok : base1_0299_leafM = base1_0299_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_0299_plainE : base1_0299.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0299_inj : Function.Injective base1_0299.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0299_ok : Leaf.okPart base1_0299 [] base1_0299_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0299_chunk0 : Leaf.unkPartM base1_0299_leaf base1_0299_leafM (List.take 32 base1_0299_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0299_chunk1 : Leaf.unkPartM base1_0299_leaf base1_0299_leafM (List.take 32 (List.drop 32 base1_0299_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0299_chunk2 : Leaf.unkPartM base1_0299_leaf base1_0299_leafM (List.take 32 (List.drop 64 base1_0299_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0299_chunk3 : Leaf.unkPartM base1_0299_leaf base1_0299_leafM (List.take 32 (List.drop 96 base1_0299_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0299_chunk4 : Leaf.unkPartM base1_0299_leaf base1_0299_leafM (List.take 32 (List.drop 128 base1_0299_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 5. -/
theorem base1_0299_chunk5 : Leaf.unkPartM base1_0299_leaf base1_0299_leafM (List.take 32 (List.drop 160 base1_0299_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0299_rest : Leaf.restPart base1_0299 base1_0299_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0299_checked : Leaf.check base1_0299 [] base1_0299_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0299) (ok := base1_0299_leaf) (chunks := [(List.take 32 base1_0299_U), (List.take 32 (List.drop 32 base1_0299_U)), (List.take 32 (List.drop 64 base1_0299_U)), (List.take 32 (List.drop 96 base1_0299_U)), (List.take 32 (List.drop 128 base1_0299_U)), (List.take 32 (List.drop 160 base1_0299_U))]) base1_0299_ok rfl ?_ base1_0299_leafM_ok ?_ base1_0299_rest
  · rw [base1_0299_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0299_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0299_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0299_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0299_chunk3
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0299_chunk4
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0299_chunk5

end Erdos151
