import MathProofs.Erdos151.RamseyClassFast

/-! Representatives 880 to 899 of the count triple (8, 17, 36) at 131 edges.
Every representative is a configuration with one leaf whose certificate the kernel
checks in parts: the entries, the unknowns in chunks (by the values of their positions and
the bit masks of their lists), and the remaining conditions. The unknowns are listed once;
the chunks are cuts of that list. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
representative 880. A private group may be empty. -/
def base1_0880 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 5}, {2, 5}, {3, 4}, {4, 5}, {0, 3, 5}],
   [8, 4, 4, 4, 3, 2, 0, 1, 1, 2, 2, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0880_nz : NeZero base1_0880.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0880_U : List (Fin base1_0880.n × Fin base1_0880.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (5 : Fin 13))]

theorem base1_0880_unknowns : base1_0880.unknownList = base1_0880_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0880_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 4 5), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3]), 1), (.pos (.impossibleFloor {1, 2} [0, 2, 3]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 10]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.sees 0 5 [6, 8, 9, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0880_leafM : List (List ℕ) :=
  [[], [], [9], [], [], [], [1073], [], [], [], [], [6976]]

/-- The masks are those of the entries. -/
theorem base1_0880_leafM_ok : base1_0880_leafM = base1_0880_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_0880_plainE : base1_0880.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0880_inj : Function.Injective base1_0880.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0880_ok : Leaf.okPart base1_0880 [] base1_0880_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0880_chunk0 : Leaf.unkPartM base1_0880_leaf base1_0880_leafM (List.take 32 base1_0880_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0880_chunk1 : Leaf.unkPartM base1_0880_leaf base1_0880_leafM (List.take 32 (List.drop 32 base1_0880_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0880_chunk2 : Leaf.unkPartM base1_0880_leaf base1_0880_leafM (List.take 32 (List.drop 64 base1_0880_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0880_chunk3 : Leaf.unkPartM base1_0880_leaf base1_0880_leafM (List.take 32 (List.drop 96 base1_0880_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0880_rest : Leaf.restPart base1_0880 base1_0880_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0880_checked : Leaf.check base1_0880 [] base1_0880_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0880) (ok := base1_0880_leaf) (chunks := [(List.take 32 base1_0880_U), (List.take 32 (List.drop 32 base1_0880_U)), (List.take 32 (List.drop 64 base1_0880_U)), (List.take 32 (List.drop 96 base1_0880_U))]) base1_0880_ok rfl ?_ base1_0880_leafM_ok ?_ base1_0880_rest
  · rw [base1_0880_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0880_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0880_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0880_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0880_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 881. A private group may be empty. -/
def base1_0881 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 4}, {1, 2}, {2, 3}, {3, 5}, {4, 5}, {3, 4, 5}],
   [8, 4, 3, 3, 3, 2, 2, 1, 1, 2, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0881_nz : NeZero base1_0881.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0881_U : List (Fin base1_0881.n × Fin base1_0881.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base1_0881_unknowns : base1_0881.unknownList = base1_0881_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0881_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 2), 2), (.pos (.cap 4), 2),
    (.pos (.cap 5), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 3), (.pos (.impossibleFloor {1, 2} [0, 2, 3, 9]), 3),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 9]), 3), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 1), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 8]), 1),
    (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9, 10]), 2), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 11]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 11, 12, 13]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 3), 1), (.pos (.contact 0 5), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 1 5), 1), (.pos (.nosilent 0 9 2 3), 1),
    (.pos (.pair 2 5 (none : Option (Fin 14))), 1), (.pos (.nosilent 0 10 3 4), 1), (.pos (.sees 0 4 [5, 8, 12, 13]), 1),
    (.pos (.sees 0 5 [6, 11, 12, 13]), 1), (.pos (.sees 2 4 [5, 8, 12, 13]), 1), (.pos (.sees 2 5 [6, 11, 12, 13]), 1),
    (.pos (.sees 4 0 [1, 7, 8]), 1), (.pos (.sees 4 4 [5, 8, 12, 13]), 1), (.pos (.sees 5 2 [3, 9, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0881_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [151], [423], [1565], [2133], [14449], [], [], [], [], [], [], [], [], [12576], [14400], [12576], [14400], [386], [12576], [1544]]

/-- The masks are those of the entries. -/
theorem base1_0881_leafM_ok : base1_0881_leafM = base1_0881_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_0881_plainE : base1_0881.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0881_inj : Function.Injective base1_0881.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0881_ok : Leaf.okPart base1_0881 [] base1_0881_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0881_chunk0 : Leaf.unkPartM base1_0881_leaf base1_0881_leafM (List.take 32 base1_0881_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0881_chunk1 : Leaf.unkPartM base1_0881_leaf base1_0881_leafM (List.take 32 (List.drop 32 base1_0881_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0881_chunk2 : Leaf.unkPartM base1_0881_leaf base1_0881_leafM (List.take 32 (List.drop 64 base1_0881_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0881_chunk3 : Leaf.unkPartM base1_0881_leaf base1_0881_leafM (List.take 32 (List.drop 96 base1_0881_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0881_chunk4 : Leaf.unkPartM base1_0881_leaf base1_0881_leafM (List.take 32 (List.drop 128 base1_0881_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0881_rest : Leaf.restPart base1_0881 base1_0881_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0881_checked : Leaf.check base1_0881 [] base1_0881_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0881) (ok := base1_0881_leaf) (chunks := [(List.take 32 base1_0881_U), (List.take 32 (List.drop 32 base1_0881_U)), (List.take 32 (List.drop 64 base1_0881_U)), (List.take 32 (List.drop 96 base1_0881_U)), (List.take 32 (List.drop 128 base1_0881_U))]) base1_0881_ok rfl ?_ base1_0881_leafM_ok ?_ base1_0881_rest
  · rw [base1_0881_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0881_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0881_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0881_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0881_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0881_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 882. A private group may be empty. -/
def base1_0882 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 4}, {1, 2}, {3, 5}, {4, 5}, {2, 3, 4}],
   [8, 4, 3, 3, 3, 2, 2, 1, 1, 2, 2, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0882_nz : NeZero base1_0882.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0882_U : List (Fin base1_0882.n × Fin base1_0882.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (6 : Fin 13)), ((12 : Fin 13), (7 : Fin 13))]

theorem base1_0882_unknowns : base1_0882.unknownList = base1_0882_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0882_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 4 6), 1), (.pos (.floor {1} [0, 2]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {1, 2} [0, 2, 3, 9]), 1), (.pos (.floor {3, 5} [0, 4, 6, 10]), 1),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 9]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 9 2 3), 1), (.pos (.sees 0 4 [5, 8, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0882_leafM : List (List ℕ) :=
  [[], [], [5], [], [], [1105], [], [], [], [], [], [6432]]

/-- The masks are those of the entries. -/
theorem base1_0882_leafM_ok : base1_0882_leafM = base1_0882_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_0882_plainE : base1_0882.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0882_inj : Function.Injective base1_0882.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0882_ok : Leaf.okPart base1_0882 [] base1_0882_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0882_chunk0 : Leaf.unkPartM base1_0882_leaf base1_0882_leafM (List.take 32 base1_0882_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0882_chunk1 : Leaf.unkPartM base1_0882_leaf base1_0882_leafM (List.take 32 (List.drop 32 base1_0882_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0882_chunk2 : Leaf.unkPartM base1_0882_leaf base1_0882_leafM (List.take 32 (List.drop 64 base1_0882_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0882_chunk3 : Leaf.unkPartM base1_0882_leaf base1_0882_leafM (List.take 32 (List.drop 96 base1_0882_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0882_rest : Leaf.restPart base1_0882 base1_0882_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0882_checked : Leaf.check base1_0882 [] base1_0882_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0882) (ok := base1_0882_leaf) (chunks := [(List.take 32 base1_0882_U), (List.take 32 (List.drop 32 base1_0882_U)), (List.take 32 (List.drop 64 base1_0882_U)), (List.take 32 (List.drop 96 base1_0882_U))]) base1_0882_ok rfl ?_ base1_0882_leafM_ok ?_ base1_0882_rest
  · rw [base1_0882_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0882_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0882_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0882_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0882_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 883. A private group may be empty. -/
def base1_0883 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 4}, {1, 2}, {3, 4}, {3, 5}, {4, 5}, {2, 3, 5}],
   [8, 4, 3, 3, 3, 2, 2, 1, 1, 2, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0883_nz : NeZero base1_0883.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0883_U : List (Fin base1_0883.n × Fin base1_0883.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base1_0883_unknowns : base1_0883.unknownList = base1_0883_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0883_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.floor {1} [0, 2]), 1), (.pos (.floor {2} [0, 3]), 2),
    (.pos (.floor {3} [0, 4]), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.impossibleFloor {1, 2} [0, 2, 3, 9]), 2),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 9]), 2), (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 5), 1), (.pos (.contact 0 6), 1), (.pos (.nosilent 0 7 1 2), 2),
    (.pos (.nosilent 0 8 1 5), 1), (.pos (.nosilent 0 9 2 3), 2), (.pos (.sees 0 3 [4, 10, 11, 13]), 1),
    (.pos (.sees 0 4 [5, 8, 10, 12]), 1), (.pos (.sees 0 5 [6, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0883_leafM : List (List ℕ) :=
  [[], [5], [9], [17], [], [], [], [], [], [], [], [], [], [], [11280], [5408], [14400]]

/-- The masks are those of the entries. -/
theorem base1_0883_leafM_ok : base1_0883_leafM = base1_0883_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_0883_plainE : base1_0883.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0883_inj : Function.Injective base1_0883.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0883_ok : Leaf.okPart base1_0883 [] base1_0883_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0883_chunk0 : Leaf.unkPartM base1_0883_leaf base1_0883_leafM (List.take 32 base1_0883_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0883_chunk1 : Leaf.unkPartM base1_0883_leaf base1_0883_leafM (List.take 32 (List.drop 32 base1_0883_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0883_chunk2 : Leaf.unkPartM base1_0883_leaf base1_0883_leafM (List.take 32 (List.drop 64 base1_0883_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0883_chunk3 : Leaf.unkPartM base1_0883_leaf base1_0883_leafM (List.take 32 (List.drop 96 base1_0883_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0883_chunk4 : Leaf.unkPartM base1_0883_leaf base1_0883_leafM (List.take 32 (List.drop 128 base1_0883_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0883_rest : Leaf.restPart base1_0883 base1_0883_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0883_checked : Leaf.check base1_0883 [] base1_0883_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0883) (ok := base1_0883_leaf) (chunks := [(List.take 32 base1_0883_U), (List.take 32 (List.drop 32 base1_0883_U)), (List.take 32 (List.drop 64 base1_0883_U)), (List.take 32 (List.drop 96 base1_0883_U)), (List.take 32 (List.drop 128 base1_0883_U))]) base1_0883_ok rfl ?_ base1_0883_leafM_ok ?_ base1_0883_rest
  · rw [base1_0883_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0883_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0883_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0883_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0883_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0883_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 884. A private group may be empty. -/
def base1_0884 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 4}, {1, 2}, {2, 4}, {3, 5}, {4, 5}, {3, 4, 5}],
   [8, 4, 3, 3, 3, 2, 2, 1, 1, 2, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0884_nz : NeZero base1_0884.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0884_U : List (Fin base1_0884.n × Fin base1_0884.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base1_0884_unknowns : base1_0884.unknownList = base1_0884_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0884_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 4 6), 1), (.pos (.floor {1} [0, 2]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {1, 2} [0, 2, 3, 9]), 1), (.pos (.floor {3, 5} [0, 4, 6, 11]), 1),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 9]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 9 2 3), 1), (.pos (.sees 0 4 [5, 8, 10, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0884_leafM : List (List ℕ) :=
  [[], [], [5], [], [], [2129], [], [], [], [], [], [13600]]

/-- The masks are those of the entries. -/
theorem base1_0884_leafM_ok : base1_0884_leafM = base1_0884_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_0884_plainE : base1_0884.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0884_inj : Function.Injective base1_0884.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0884_ok : Leaf.okPart base1_0884 [] base1_0884_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0884_chunk0 : Leaf.unkPartM base1_0884_leaf base1_0884_leafM (List.take 32 base1_0884_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0884_chunk1 : Leaf.unkPartM base1_0884_leaf base1_0884_leafM (List.take 32 (List.drop 32 base1_0884_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0884_chunk2 : Leaf.unkPartM base1_0884_leaf base1_0884_leafM (List.take 32 (List.drop 64 base1_0884_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0884_chunk3 : Leaf.unkPartM base1_0884_leaf base1_0884_leafM (List.take 32 (List.drop 96 base1_0884_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0884_chunk4 : Leaf.unkPartM base1_0884_leaf base1_0884_leafM (List.take 32 (List.drop 128 base1_0884_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0884_rest : Leaf.restPart base1_0884 base1_0884_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0884_checked : Leaf.check base1_0884 [] base1_0884_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0884) (ok := base1_0884_leaf) (chunks := [(List.take 32 base1_0884_U), (List.take 32 (List.drop 32 base1_0884_U)), (List.take 32 (List.drop 64 base1_0884_U)), (List.take 32 (List.drop 96 base1_0884_U)), (List.take 32 (List.drop 128 base1_0884_U))]) base1_0884_ok rfl ?_ base1_0884_leafM_ok ?_ base1_0884_rest
  · rw [base1_0884_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0884_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0884_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0884_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0884_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0884_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 885. A private group may be empty. -/
def base1_0885 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 4}, {1, 2}, {3, 4}, {3, 5}, {4, 5}, {2, 4, 5}],
   [8, 4, 3, 3, 3, 2, 2, 1, 1, 2, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0885_nz : NeZero base1_0885.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0885_U : List (Fin base1_0885.n × Fin base1_0885.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base1_0885_unknowns : base1_0885.unknownList = base1_0885_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0885_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 4 6), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {1, 2} [0, 2, 3, 9]), 1), (.pos (.floor {3, 5} [0, 4, 6, 11]), 1),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 9]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 9 2 3), 1), (.pos (.sees 0 4 [5, 8, 10, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0885_leafM : List (List ℕ) :=
  [[], [], [9], [], [], [2129], [], [], [], [], [], [13600]]

/-- The masks are those of the entries. -/
theorem base1_0885_leafM_ok : base1_0885_leafM = base1_0885_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_0885_plainE : base1_0885.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0885_inj : Function.Injective base1_0885.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0885_ok : Leaf.okPart base1_0885 [] base1_0885_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0885_chunk0 : Leaf.unkPartM base1_0885_leaf base1_0885_leafM (List.take 32 base1_0885_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0885_chunk1 : Leaf.unkPartM base1_0885_leaf base1_0885_leafM (List.take 32 (List.drop 32 base1_0885_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0885_chunk2 : Leaf.unkPartM base1_0885_leaf base1_0885_leafM (List.take 32 (List.drop 64 base1_0885_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0885_chunk3 : Leaf.unkPartM base1_0885_leaf base1_0885_leafM (List.take 32 (List.drop 96 base1_0885_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0885_chunk4 : Leaf.unkPartM base1_0885_leaf base1_0885_leafM (List.take 32 (List.drop 128 base1_0885_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0885_rest : Leaf.restPart base1_0885 base1_0885_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0885_checked : Leaf.check base1_0885 [] base1_0885_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0885) (ok := base1_0885_leaf) (chunks := [(List.take 32 base1_0885_U), (List.take 32 (List.drop 32 base1_0885_U)), (List.take 32 (List.drop 64 base1_0885_U)), (List.take 32 (List.drop 96 base1_0885_U)), (List.take 32 (List.drop 128 base1_0885_U))]) base1_0885_ok rfl ?_ base1_0885_leafM_ok ?_ base1_0885_rest
  · rw [base1_0885_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0885_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0885_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0885_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0885_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0885_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 886. A private group may be empty. -/
def base1_0886 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 4}, {1, 2}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {3, 4, 5}],
   [8, 4, 3, 3, 3, 2, 2, 1, 1, 2, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0886_nz : NeZero base1_0886.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0886_U : List (Fin base1_0886.n × Fin base1_0886.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (9 : Fin 15))]

theorem base1_0886_unknowns : base1_0886.unknownList = base1_0886_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0886_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.cap 4), 1), (.pos (.cap 5), 1), (.pos (.cap 6), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 3), (.pos (.impossibleFloor {1, 2} [0, 2, 3, 9]), 3), (.pos (.floor {3, 4} [0, 4, 5, 11]), 1),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 9]), 3), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 8]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9]), 1),
    (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 9, 10]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 12]), 1), (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 11, 12, 13, 14]), 1),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 2), 2),
    (.pos (.pair 1 3 (none : Option (Fin 15))), 1), (.pos (.nosilent 0 8 1 5), 1), (.pos (.nosilent 0 9 2 3), 1),
    (.pos (.pair 5 6 (some 13 : Option (Fin 15))), 1), (.pos (.sees 0 4 [5, 8, 11, 13, 14]), 1), (.pos (.sees 0 5 [6, 10, 12, 13, 14]), 1),
    (.pos (.sees 3 4 [5, 8, 11, 13, 14]), 1), (.pos (.sees 4 0 [1, 7, 8]), 1), (.pos (.sees 5 2 [3, 9, 10]), 1),
    (.pos (.sees 6 0 [1, 7, 8]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0886_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [2097], [], [423], [541], [1613], [5209], [30837], [], [], [], [], [], [], [], [26912], [29760], [26912], [386], [1544], [386]]

/-- The masks are those of the entries. -/
theorem base1_0886_leafM_ok : base1_0886_leafM = base1_0886_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_0886_plainE : base1_0886.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0886_inj : Function.Injective base1_0886.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0886_ok : Leaf.okPart base1_0886 [] base1_0886_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0886_chunk0 : Leaf.unkPartM base1_0886_leaf base1_0886_leafM (List.take 32 base1_0886_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0886_chunk1 : Leaf.unkPartM base1_0886_leaf base1_0886_leafM (List.take 32 (List.drop 32 base1_0886_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0886_chunk2 : Leaf.unkPartM base1_0886_leaf base1_0886_leafM (List.take 32 (List.drop 64 base1_0886_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0886_chunk3 : Leaf.unkPartM base1_0886_leaf base1_0886_leafM (List.take 32 (List.drop 96 base1_0886_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0886_chunk4 : Leaf.unkPartM base1_0886_leaf base1_0886_leafM (List.take 32 (List.drop 128 base1_0886_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0886_rest : Leaf.restPart base1_0886 base1_0886_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0886_checked : Leaf.check base1_0886 [] base1_0886_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0886) (ok := base1_0886_leaf) (chunks := [(List.take 32 base1_0886_U), (List.take 32 (List.drop 32 base1_0886_U)), (List.take 32 (List.drop 64 base1_0886_U)), (List.take 32 (List.drop 96 base1_0886_U)), (List.take 32 (List.drop 128 base1_0886_U))]) base1_0886_ok rfl ?_ base1_0886_leafM_ok ?_ base1_0886_rest
  · rw [base1_0886_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0886_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0886_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0886_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0886_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0886_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 887. A private group may be empty. -/
def base1_0887 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 4}, {1, 2}, {2, 3}, {3, 5}, {4, 5}, {1, 2, 3}],
   [8, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0887_nz : NeZero base1_0887.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0887_U : List (Fin base1_0887.n × Fin base1_0887.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (13 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (12 : Fin 14))]

theorem base1_0887_unknowns : base1_0887.unknownList = base1_0887_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0887_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 2), 1), (.pos (.cap 4), 1),
    (.pos (.cap 5), 1), (.pos (.paircap 5 6), 2), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 3),
    (.pos (.floor {1, 3} [0, 2, 4]), 1), (.pos (.floor {4, 5} [0, 5, 6, 12]), 2), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 8]), 1),
    (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9, 10, 13]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 11, 12]), 1), (.pos (.contact 0 1), 2),
    (.pos (.contact 0 3), 2), (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 1 5), 2),
    (.pos (.nosilent 0 9 2 3), 1), (.pos (.pair 2 5 (none : Option (Fin 14))), 1), (.pos (.nosilent 0 10 3 4), 1),
    (.pos (.pair 4 5 (none : Option (Fin 14))), 1), (.pos (.sees 0 1 [2, 7, 9, 13]), 1), (.pos (.sees 0 3 [4, 10, 11, 13]), 1),
    (.pos (.sees 2 5 [6, 11, 12]), 1), (.pos (.sees 4 0 [1, 7, 8]), 1), (.pos (.sees 5 2 [3, 9, 10, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0887_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [21], [4193], [423], [9757], [6257], [], [], [], [], [], [], [], [], [8836], [11280], [6208], [386], [9736]]

/-- The masks are those of the entries. -/
theorem base1_0887_leafM_ok : base1_0887_leafM = base1_0887_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_0887_plainE : base1_0887.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0887_inj : Function.Injective base1_0887.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0887_ok : Leaf.okPart base1_0887 [] base1_0887_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0887_chunk0 : Leaf.unkPartM base1_0887_leaf base1_0887_leafM (List.take 32 base1_0887_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0887_chunk1 : Leaf.unkPartM base1_0887_leaf base1_0887_leafM (List.take 32 (List.drop 32 base1_0887_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0887_chunk2 : Leaf.unkPartM base1_0887_leaf base1_0887_leafM (List.take 32 (List.drop 64 base1_0887_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0887_chunk3 : Leaf.unkPartM base1_0887_leaf base1_0887_leafM (List.take 32 (List.drop 96 base1_0887_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0887_chunk4 : Leaf.unkPartM base1_0887_leaf base1_0887_leafM (List.take 32 (List.drop 128 base1_0887_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0887_rest : Leaf.restPart base1_0887 base1_0887_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0887_checked : Leaf.check base1_0887 [] base1_0887_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0887) (ok := base1_0887_leaf) (chunks := [(List.take 32 base1_0887_U), (List.take 32 (List.drop 32 base1_0887_U)), (List.take 32 (List.drop 64 base1_0887_U)), (List.take 32 (List.drop 96 base1_0887_U)), (List.take 32 (List.drop 128 base1_0887_U))]) base1_0887_ok rfl ?_ base1_0887_leafM_ok ?_ base1_0887_rest
  · rw [base1_0887_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0887_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0887_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0887_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0887_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0887_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 888. A private group may be empty. -/
def base1_0888 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 4}, {1, 2}, {2, 4}, {3, 5}, {4, 5}, {1, 2, 3}],
   [8, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 2, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0888_nz : NeZero base1_0888.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0888_U : List (Fin base1_0888.n × Fin base1_0888.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (13 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (12 : Fin 14))]

theorem base1_0888_unknowns : base1_0888.unknownList = base1_0888_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0888_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 6), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1),
    (.pos (.floor {3, 5} [0, 4, 6, 11]), 1), (.pos (.floor {4, 5} [0, 5, 6, 12]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 1 5), 1),
    (.pos (.pair 2 6 (none : Option (Fin 14))), 1), (.pos (.sees 0 2 [3, 9, 10, 13]), 1), (.pos (.sees 6 0 [1, 7, 8]), 1),
    (.pos (.sees 6 2 [3, 9, 10, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0888_leafM : List (List ℕ) :=
  [[], [], [], [2129], [4193], [], [], [], [], [], [9736], [386], [9736]]

/-- The masks are those of the entries. -/
theorem base1_0888_leafM_ok : base1_0888_leafM = base1_0888_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_0888_plainE : base1_0888.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0888_inj : Function.Injective base1_0888.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0888_ok : Leaf.okPart base1_0888 [] base1_0888_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0888_chunk0 : Leaf.unkPartM base1_0888_leaf base1_0888_leafM (List.take 32 base1_0888_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0888_chunk1 : Leaf.unkPartM base1_0888_leaf base1_0888_leafM (List.take 32 (List.drop 32 base1_0888_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0888_chunk2 : Leaf.unkPartM base1_0888_leaf base1_0888_leafM (List.take 32 (List.drop 64 base1_0888_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0888_chunk3 : Leaf.unkPartM base1_0888_leaf base1_0888_leafM (List.take 32 (List.drop 96 base1_0888_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0888_chunk4 : Leaf.unkPartM base1_0888_leaf base1_0888_leafM (List.take 32 (List.drop 128 base1_0888_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0888_rest : Leaf.restPart base1_0888 base1_0888_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0888_checked : Leaf.check base1_0888 [] base1_0888_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0888) (ok := base1_0888_leaf) (chunks := [(List.take 32 base1_0888_U), (List.take 32 (List.drop 32 base1_0888_U)), (List.take 32 (List.drop 64 base1_0888_U)), (List.take 32 (List.drop 96 base1_0888_U)), (List.take 32 (List.drop 128 base1_0888_U))]) base1_0888_ok rfl ?_ base1_0888_leafM_ok ?_ base1_0888_rest
  · rw [base1_0888_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0888_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0888_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0888_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0888_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0888_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 889. A private group may be empty. -/
def base1_0889 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 4}, {1, 2}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {1, 2, 3}],
   [8, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0889_nz : NeZero base1_0889.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0889_U : List (Fin base1_0889.n × Fin base1_0889.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (14 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (14 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (14 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (5 : Fin 15)), ((14 : Fin 15), (6 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (13 : Fin 15))]

theorem base1_0889_unknowns : base1_0889.unknownList = base1_0889_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0889_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 2), 1), (.pos (.cap 4), 1),
    (.pos (.cap 5), 1), (.pos (.cap 6), 1), (.pos (.paircap 10 11), 1),
    (.pos (.floor {1} [0, 2]), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 4), (.pos (.floor {2, 5} [0, 3, 6, 10]), 1),
    (.pos (.floor {3, 5} [0, 4, 6, 12]), 1), (.pos (.floor {4, 5} [0, 5, 6, 13]), 1), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 8]), 1),
    (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9, 14]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 11]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 11, 12, 13]), 1),
    (.pos (.contact 0 1), 3), (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 2), 3),
    (.pos (.nosilent 0 8 1 5), 2), (.pos (.pair 1 6 (none : Option (Fin 15))), 1), (.pos (.nosilent 0 9 2 3), 1),
    (.pos (.sees 0 2 [3, 9, 10, 14]), 2), (.pos (.sees 0 3 [4, 11, 12, 14]), 1), (.pos (.sees 0 4 [5, 8, 11, 13]), 1),
    (.pos (.sees 0 5 [6, 10, 12, 13]), 1), (.pos (.sees 2 5 [6, 10, 12, 13]), 1), (.pos (.sees 4 0 [1, 7, 8]), 1),
    (.pos (.sees 5 2 [3, 9, 10, 14]), 1), (.pos (.sees 6 1 [2, 7, 9, 14]), 1), (.pos (.sees 10 3 [4, 11, 12, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0889_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [5], [], [1097], [4177], [8289], [423], [16925], [2101], [14449], [], [], [], [], [], [], [17928], [22544], [10528], [13376], [13376], [386], [17928], [17028], [22544]]

/-- The masks are those of the entries. -/
theorem base1_0889_leafM_ok : base1_0889_leafM = base1_0889_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_0889_plainE : base1_0889.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0889_inj : Function.Injective base1_0889.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0889_ok : Leaf.okPart base1_0889 [] base1_0889_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0889_chunk0 : Leaf.unkPartM base1_0889_leaf base1_0889_leafM (List.take 32 base1_0889_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0889_chunk1 : Leaf.unkPartM base1_0889_leaf base1_0889_leafM (List.take 32 (List.drop 32 base1_0889_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0889_chunk2 : Leaf.unkPartM base1_0889_leaf base1_0889_leafM (List.take 32 (List.drop 64 base1_0889_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0889_chunk3 : Leaf.unkPartM base1_0889_leaf base1_0889_leafM (List.take 32 (List.drop 96 base1_0889_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0889_chunk4 : Leaf.unkPartM base1_0889_leaf base1_0889_leafM (List.take 32 (List.drop 128 base1_0889_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0889_rest : Leaf.restPart base1_0889 base1_0889_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0889_checked : Leaf.check base1_0889 [] base1_0889_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0889) (ok := base1_0889_leaf) (chunks := [(List.take 32 base1_0889_U), (List.take 32 (List.drop 32 base1_0889_U)), (List.take 32 (List.drop 64 base1_0889_U)), (List.take 32 (List.drop 96 base1_0889_U)), (List.take 32 (List.drop 128 base1_0889_U))]) base1_0889_ok rfl ?_ base1_0889_leafM_ok ?_ base1_0889_rest
  · rw [base1_0889_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0889_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0889_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0889_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0889_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0889_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 890. A private group may be empty. -/
def base1_0890 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 4}, {1, 2}, {2, 3}, {3, 5}, {4, 5}, {1, 2, 4}],
   [8, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 2, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0890_nz : NeZero base1_0890.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0890_U : List (Fin base1_0890.n × Fin base1_0890.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (13 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (11 : Fin 14))]

theorem base1_0890_unknowns : base1_0890.unknownList = base1_0890_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0890_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 4 6), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.floor {3, 5} [0, 4, 6, 11]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 9 2 3), 1),
    (.pos (.nosilent 0 10 3 4), 1), (.pos (.sees 0 4 [5, 8, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0890_leafM : List (List ℕ) :=
  [[], [], [9], [], [2129], [], [], [], [], [], [12576]]

/-- The masks are those of the entries. -/
theorem base1_0890_leafM_ok : base1_0890_leafM = base1_0890_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_0890_plainE : base1_0890.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0890_inj : Function.Injective base1_0890.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0890_ok : Leaf.okPart base1_0890 [] base1_0890_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0890_chunk0 : Leaf.unkPartM base1_0890_leaf base1_0890_leafM (List.take 32 base1_0890_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0890_chunk1 : Leaf.unkPartM base1_0890_leaf base1_0890_leafM (List.take 32 (List.drop 32 base1_0890_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0890_chunk2 : Leaf.unkPartM base1_0890_leaf base1_0890_leafM (List.take 32 (List.drop 64 base1_0890_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0890_chunk3 : Leaf.unkPartM base1_0890_leaf base1_0890_leafM (List.take 32 (List.drop 96 base1_0890_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0890_chunk4 : Leaf.unkPartM base1_0890_leaf base1_0890_leafM (List.take 32 (List.drop 128 base1_0890_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0890_rest : Leaf.restPart base1_0890 base1_0890_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0890_checked : Leaf.check base1_0890 [] base1_0890_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0890) (ok := base1_0890_leaf) (chunks := [(List.take 32 base1_0890_U), (List.take 32 (List.drop 32 base1_0890_U)), (List.take 32 (List.drop 64 base1_0890_U)), (List.take 32 (List.drop 96 base1_0890_U)), (List.take 32 (List.drop 128 base1_0890_U))]) base1_0890_ok rfl ?_ base1_0890_leafM_ok ?_ base1_0890_rest
  · rw [base1_0890_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0890_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0890_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0890_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0890_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0890_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 891. A private group may be empty. -/
def base1_0891 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 4}, {1, 2}, {2, 4}, {3, 5}, {4, 5}, {1, 2, 4}],
   [8, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 3, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0891_nz : NeZero base1_0891.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0891_U : List (Fin base1_0891.n × Fin base1_0891.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((11 : Fin 14), (13 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (11 : Fin 14))]

theorem base1_0891_unknowns : base1_0891.unknownList = base1_0891_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0891_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 3), 2), (.pos (.cap 9), 1), (.pos (.paircap 4 6), 4),
    (.pos (.paircap 5 7), 1), (.pos (.paircap 7 10), 1), (.pos (.paircap 7 12), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 4), (.pos (.floor {0, 2} [0, 1, 3]), 1), (.pos (.floor {1, 2} [0, 2, 3, 9]), 1),
    (.pos (.impossibleFloor {3, 5} [0, 4, 6, 11]), 4), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 9]), 1), (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 11]), 1),
    (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 11]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11]), 2), (.pos (.floor {0, 1, 2, 4} [0, 1, 2, 3, 5, 7, 8, 9, 10, 13]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 2), 2),
    (.pos (.nosilent 0 9 2 3), 2), (.pos (.sees 0 4 [5, 8, 10, 12, 13]), 3), (.pos (.sees 3 4 [5, 8, 10, 12, 13]), 1),
    (.pos (.sees 9 3 [4, 11]), 1), (.pos (.sees 12 0 [1, 7, 8]), 1), (.pos (.sees 12 2 [3, 9, 10, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0891_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [11], [525], [], [655], [2131], [2133], [2137], [10159], [], [], [], [], [13600], [13600], [2064], [386], [9736]]

/-- The masks are those of the entries. -/
theorem base1_0891_leafM_ok : base1_0891_leafM = base1_0891_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_0891_plainE : base1_0891.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0891_inj : Function.Injective base1_0891.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0891_ok : Leaf.okPart base1_0891 [] base1_0891_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0891_chunk0 : Leaf.unkPartM base1_0891_leaf base1_0891_leafM (List.take 32 base1_0891_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0891_chunk1 : Leaf.unkPartM base1_0891_leaf base1_0891_leafM (List.take 32 (List.drop 32 base1_0891_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0891_chunk2 : Leaf.unkPartM base1_0891_leaf base1_0891_leafM (List.take 32 (List.drop 64 base1_0891_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0891_chunk3 : Leaf.unkPartM base1_0891_leaf base1_0891_leafM (List.take 32 (List.drop 96 base1_0891_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0891_chunk4 : Leaf.unkPartM base1_0891_leaf base1_0891_leafM (List.take 32 (List.drop 128 base1_0891_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0891_rest : Leaf.restPart base1_0891 base1_0891_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0891_checked : Leaf.check base1_0891 [] base1_0891_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0891) (ok := base1_0891_leaf) (chunks := [(List.take 32 base1_0891_U), (List.take 32 (List.drop 32 base1_0891_U)), (List.take 32 (List.drop 64 base1_0891_U)), (List.take 32 (List.drop 96 base1_0891_U)), (List.take 32 (List.drop 128 base1_0891_U))]) base1_0891_ok rfl ?_ base1_0891_leafM_ok ?_ base1_0891_rest
  · rw [base1_0891_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0891_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0891_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0891_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0891_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0891_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 892. A private group may be empty. -/
def base1_0892 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 4}, {1, 2}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {1, 2, 4}],
   [8, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0892_nz : NeZero base1_0892.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0892_U : List (Fin base1_0892.n × Fin base1_0892.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (14 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (14 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (6 : Fin 15)), ((14 : Fin 15), (12 : Fin 15))]

theorem base1_0892_unknowns : base1_0892.unknownList = base1_0892_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0892_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 6), 2), (.pos (.paircap 10 11), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {2, 5} [0, 3, 6, 10]), 2), (.pos (.floor {3, 5} [0, 4, 6, 12]), 2),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 2), (.pos (.nosilent 0 7 1 2), 2),
    (.pos (.pair 1 6 (none : Option (Fin 15))), 1), (.pos (.nosilent 0 9 2 3), 2), (.pos (.pair 2 6 (none : Option (Fin 15))), 1),
    (.pos (.pair 5 6 (some 13 : Option (Fin 15))), 1), (.pos (.sees 0 4 [5, 8, 11, 13, 14]), 2), (.pos (.sees 6 0 [1, 7, 8]), 1),
    (.pos (.sees 6 1 [2, 7, 9, 14]), 1), (.pos (.sees 6 4 [5, 8, 11, 13, 14]), 1), (.pos (.sees 11 5 [6, 10, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0892_leafM : List (List ℕ) :=
  [[], [], [], [], [1097], [4177], [], [], [], [], [], [], [], [26912], [386], [17028], [26912], [13376]]

/-- The masks are those of the entries. -/
theorem base1_0892_leafM_ok : base1_0892_leafM = base1_0892_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_0892_plainE : base1_0892.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0892_inj : Function.Injective base1_0892.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0892_ok : Leaf.okPart base1_0892 [] base1_0892_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0892_chunk0 : Leaf.unkPartM base1_0892_leaf base1_0892_leafM (List.take 32 base1_0892_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0892_chunk1 : Leaf.unkPartM base1_0892_leaf base1_0892_leafM (List.take 32 (List.drop 32 base1_0892_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0892_chunk2 : Leaf.unkPartM base1_0892_leaf base1_0892_leafM (List.take 32 (List.drop 64 base1_0892_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0892_chunk3 : Leaf.unkPartM base1_0892_leaf base1_0892_leafM (List.take 32 (List.drop 96 base1_0892_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0892_chunk4 : Leaf.unkPartM base1_0892_leaf base1_0892_leafM (List.take 32 (List.drop 128 base1_0892_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0892_rest : Leaf.restPart base1_0892 base1_0892_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0892_checked : Leaf.check base1_0892 [] base1_0892_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0892) (ok := base1_0892_leaf) (chunks := [(List.take 32 base1_0892_U), (List.take 32 (List.drop 32 base1_0892_U)), (List.take 32 (List.drop 64 base1_0892_U)), (List.take 32 (List.drop 96 base1_0892_U)), (List.take 32 (List.drop 128 base1_0892_U))]) base1_0892_ok rfl ?_ base1_0892_leafM_ok ?_ base1_0892_rest
  · rw [base1_0892_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0892_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0892_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0892_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0892_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0892_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 893. A private group may be empty. -/
def base1_0893 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 4}, {1, 2}, {2, 3}, {3, 4}, {3, 5}, {4, 5}, {1, 2, 5}],
   [8, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0893_nz : NeZero base1_0893.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0893_U : List (Fin base1_0893.n × Fin base1_0893.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (14 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (14 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (5 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (11 : Fin 15))]

theorem base1_0893_unknowns : base1_0893.unknownList = base1_0893_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0893_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 5), (.pos (.cap 2), 2), (.pos (.cap 4), 2),
    (.pos (.cap 5), 2), (.pos (.paircap 6 11), 2), (.pos (.paircap 7 10), 2),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 5), (.pos (.floor {1, 2} [0, 2, 3, 9]), 2), (.pos (.floor {2, 3} [0, 3, 4, 10]), 2),
    (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 8]), 2), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 11]), 2), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 11, 12, 13]), 2),
    (.pos (.contact 0 1), 3), (.pos (.contact 0 4), 1), (.pos (.contact 0 5), 1),
    (.pos (.nosilent 0 7 1 2), 2), (.pos (.pair 1 4 (none : Option (Fin 15))), 2), (.pos (.nosilent 0 8 1 5), 3),
    (.pos (.nosilent 0 9 2 3), 1), (.pos (.nosilent 0 10 3 4), 2), (.pos (.sees 0 1 [2, 7, 9, 14]), 1),
    (.pos (.sees 0 2 [3, 9, 10, 14]), 1), (.pos (.sees 0 5 [6, 12, 13, 14]), 3), (.pos (.sees 2 5 [6, 12, 13, 14]), 2),
    (.pos (.sees 4 1 [2, 7, 9, 14]), 2), (.pos (.sees 5 2 [3, 9, 10, 14]), 2), (.pos (.sees 10 1 [2, 7, 9, 14]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0893_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [525], [1049], [423], [2101], [14449], [], [], [], [], [], [], [], [], [17028], [17928], [28736], [28736], [17028], [17928], [17028]]

/-- The masks are those of the entries. -/
theorem base1_0893_leafM_ok : base1_0893_leafM = base1_0893_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_0893_plainE : base1_0893.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0893_inj : Function.Injective base1_0893.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0893_ok : Leaf.okPart base1_0893 [] base1_0893_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0893_chunk0 : Leaf.unkPartM base1_0893_leaf base1_0893_leafM (List.take 32 base1_0893_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0893_chunk1 : Leaf.unkPartM base1_0893_leaf base1_0893_leafM (List.take 32 (List.drop 32 base1_0893_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0893_chunk2 : Leaf.unkPartM base1_0893_leaf base1_0893_leafM (List.take 32 (List.drop 64 base1_0893_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0893_chunk3 : Leaf.unkPartM base1_0893_leaf base1_0893_leafM (List.take 32 (List.drop 96 base1_0893_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0893_chunk4 : Leaf.unkPartM base1_0893_leaf base1_0893_leafM (List.take 32 (List.drop 128 base1_0893_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0893_rest : Leaf.restPart base1_0893 base1_0893_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0893_checked : Leaf.check base1_0893 [] base1_0893_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0893) (ok := base1_0893_leaf) (chunks := [(List.take 32 base1_0893_U), (List.take 32 (List.drop 32 base1_0893_U)), (List.take 32 (List.drop 64 base1_0893_U)), (List.take 32 (List.drop 96 base1_0893_U)), (List.take 32 (List.drop 128 base1_0893_U))]) base1_0893_ok rfl ?_ base1_0893_leafM_ok ?_ base1_0893_rest
  · rw [base1_0893_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0893_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0893_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0893_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0893_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0893_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 894. A private group may be empty. -/
def base1_0894 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 4}, {1, 2}, {2, 4}, {3, 4}, {3, 5}, {4, 5}, {1, 2, 5}],
   [8, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0894_nz : NeZero base1_0894.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0894_U : List (Fin base1_0894.n × Fin base1_0894.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (14 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (14 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (5 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (11 : Fin 15))]

theorem base1_0894_unknowns : base1_0894.unknownList = base1_0894_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0894_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 4 6), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.floor {3, 5} [0, 4, 6, 12]), 1), (.pos (.contact 0 1), 1),
    (.pos (.sees 0 1 [2, 7, 9, 14]), 1), (.pos (.sees 0 4 [5, 8, 10, 11, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0894_leafM : List (List ℕ) :=
  [[], [], [9], [], [4177], [], [17028], [11552]]

/-- The masks are those of the entries. -/
theorem base1_0894_leafM_ok : base1_0894_leafM = base1_0894_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_0894_plainE : base1_0894.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0894_inj : Function.Injective base1_0894.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0894_ok : Leaf.okPart base1_0894 [] base1_0894_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0894_chunk0 : Leaf.unkPartM base1_0894_leaf base1_0894_leafM (List.take 32 base1_0894_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0894_chunk1 : Leaf.unkPartM base1_0894_leaf base1_0894_leafM (List.take 32 (List.drop 32 base1_0894_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0894_chunk2 : Leaf.unkPartM base1_0894_leaf base1_0894_leafM (List.take 32 (List.drop 64 base1_0894_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0894_chunk3 : Leaf.unkPartM base1_0894_leaf base1_0894_leafM (List.take 32 (List.drop 96 base1_0894_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0894_chunk4 : Leaf.unkPartM base1_0894_leaf base1_0894_leafM (List.take 32 (List.drop 128 base1_0894_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0894_rest : Leaf.restPart base1_0894 base1_0894_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0894_checked : Leaf.check base1_0894 [] base1_0894_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0894) (ok := base1_0894_leaf) (chunks := [(List.take 32 base1_0894_U), (List.take 32 (List.drop 32 base1_0894_U)), (List.take 32 (List.drop 64 base1_0894_U)), (List.take 32 (List.drop 96 base1_0894_U)), (List.take 32 (List.drop 128 base1_0894_U))]) base1_0894_ok rfl ?_ base1_0894_leafM_ok ?_ base1_0894_rest
  · rw [base1_0894_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0894_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0894_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0894_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0894_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0894_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 895. A private group may be empty. -/
def base1_0895 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 4}, {1, 2}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {1, 2, 5}],
   [8, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 2, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0895_nz : NeZero base1_0895.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0895_U : List (Fin base1_0895.n × Fin base1_0895.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (14 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((11 : Fin 15), (14 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (5 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (11 : Fin 15))]

theorem base1_0895_unknowns : base1_0895.unknownList = base1_0895_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0895_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 4 5), 1), (.pos (.floor {1} [0, 2]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.floor {3, 4} [0, 4, 5, 11]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 1 5), 1),
    (.pos (.nosilent 0 9 2 3), 1), (.pos (.sees 0 5 [6, 10, 12, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0895_leafM : List (List ℕ) :=
  [[], [], [5], [], [2097], [], [], [], [], [], [29760]]

/-- The masks are those of the entries. -/
theorem base1_0895_leafM_ok : base1_0895_leafM = base1_0895_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_0895_plainE : base1_0895.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0895_inj : Function.Injective base1_0895.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0895_ok : Leaf.okPart base1_0895 [] base1_0895_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0895_chunk0 : Leaf.unkPartM base1_0895_leaf base1_0895_leafM (List.take 32 base1_0895_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0895_chunk1 : Leaf.unkPartM base1_0895_leaf base1_0895_leafM (List.take 32 (List.drop 32 base1_0895_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0895_chunk2 : Leaf.unkPartM base1_0895_leaf base1_0895_leafM (List.take 32 (List.drop 64 base1_0895_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0895_chunk3 : Leaf.unkPartM base1_0895_leaf base1_0895_leafM (List.take 32 (List.drop 96 base1_0895_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0895_chunk4 : Leaf.unkPartM base1_0895_leaf base1_0895_leafM (List.take 32 (List.drop 128 base1_0895_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0895_rest : Leaf.restPart base1_0895 base1_0895_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0895_checked : Leaf.check base1_0895 [] base1_0895_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0895) (ok := base1_0895_leaf) (chunks := [(List.take 32 base1_0895_U), (List.take 32 (List.drop 32 base1_0895_U)), (List.take 32 (List.drop 64 base1_0895_U)), (List.take 32 (List.drop 96 base1_0895_U)), (List.take 32 (List.drop 128 base1_0895_U))]) base1_0895_ok rfl ?_ base1_0895_leafM_ok ?_ base1_0895_rest
  · rw [base1_0895_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0895_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0895_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0895_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0895_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0895_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 896. A private group may be empty. -/
def base1_0896 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 4}, {1, 2}, {1, 3}, {2, 3}, {4, 5}, {2, 3, 5}],
   [8, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0896_nz : NeZero base1_0896.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0896_U : List (Fin base1_0896.n × Fin base1_0896.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base1_0896_unknowns : base1_0896.unknownList = base1_0896_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0896_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 4), 1), (.pos (.paircap 5 6), 2),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {1, 3} [0, 2, 4, 10]), 1), (.pos (.floor {2, 3} [0, 3, 4, 11]), 1),
    (.pos (.floor {4, 5} [0, 5, 6, 12]), 2), (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 2), 2), (.pos (.nosilent 0 8 1 5), 2),
    (.pos (.nosilent 0 9 2 3), 2), (.pos (.pair 4 5 (none : Option (Fin 14))), 1), (.pos (.sees 0 3 [4, 10, 11, 13]), 1),
    (.pos (.sees 4 0 [1, 7, 8]), 1), (.pos (.sees 4 5 [6, 12, 13]), 1), (.pos (.sees 9 3 [4, 10, 11, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0896_leafM : List (List ℕ) :=
  [[], [], [], [], [1045], [2073], [4193], [], [], [], [], [], [], [], [11280], [386], [12352], [11280]]

/-- The masks are those of the entries. -/
theorem base1_0896_leafM_ok : base1_0896_leafM = base1_0896_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_0896_plainE : base1_0896.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0896_inj : Function.Injective base1_0896.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0896_ok : Leaf.okPart base1_0896 [] base1_0896_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0896_chunk0 : Leaf.unkPartM base1_0896_leaf base1_0896_leafM (List.take 32 base1_0896_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0896_chunk1 : Leaf.unkPartM base1_0896_leaf base1_0896_leafM (List.take 32 (List.drop 32 base1_0896_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0896_chunk2 : Leaf.unkPartM base1_0896_leaf base1_0896_leafM (List.take 32 (List.drop 64 base1_0896_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0896_chunk3 : Leaf.unkPartM base1_0896_leaf base1_0896_leafM (List.take 32 (List.drop 96 base1_0896_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0896_chunk4 : Leaf.unkPartM base1_0896_leaf base1_0896_leafM (List.take 32 (List.drop 128 base1_0896_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0896_rest : Leaf.restPart base1_0896 base1_0896_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0896_checked : Leaf.check base1_0896 [] base1_0896_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0896) (ok := base1_0896_leaf) (chunks := [(List.take 32 base1_0896_U), (List.take 32 (List.drop 32 base1_0896_U)), (List.take 32 (List.drop 64 base1_0896_U)), (List.take 32 (List.drop 96 base1_0896_U)), (List.take 32 (List.drop 128 base1_0896_U))]) base1_0896_ok rfl ?_ base1_0896_leafM_ok ?_ base1_0896_rest
  · rw [base1_0896_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0896_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0896_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0896_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0896_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0896_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 897. A private group may be empty. -/
def base1_0897 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 4}, {1, 2}, {1, 3}, {2, 3}, {3, 5}, {4, 5}, {2, 4, 5}],
   [8, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0897_nz : NeZero base1_0897.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0897_U : List (Fin base1_0897.n × Fin base1_0897.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (14 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (13 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (11 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (10 : Fin 15))]

theorem base1_0897_unknowns : base1_0897.unknownList = base1_0897_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0897_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 5), (.pos (.cap 1), 1), (.pos (.cap 2), 3),
    (.pos (.cap 3), 1), (.pos (.cap 4), 2), (.pos (.cap 10), 1),
    (.pos (.paircap 5 7), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 5), (.pos (.floor {1, 2} [0, 2, 3, 9]), 1),
    (.pos (.floor {2, 3} [0, 3, 4, 11]), 1), (.pos (.floor {3, 5} [0, 4, 6, 12]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 9]), 1),
    (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 10]), 2), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 8]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9, 10, 11]), 2),
    (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 10, 12]), 1), (.pos (.contact 0 1), 2), (.pos (.contact 0 3), 1),
    (.pos (.contact 0 5), 2), (.pos (.nosilent 0 7 1 2), 1), (.pos (.pair 1 3 (none : Option (Fin 15))), 1),
    (.pos (.pair 1 4 (none : Option (Fin 15))), 1), (.pos (.nosilent 0 8 1 5), 2), (.pos (.nosilent 0 9 2 3), 1),
    (.pos (.nosilent 0 10 2 4), 1), (.pos (.nosilent 0 11 3 4), 2), (.pos (.pair 3 5 (none : Option (Fin 15))), 1),
    (.pos (.sees 0 4 [5, 8, 13, 14]), 2), (.pos (.sees 0 5 [6, 12, 13, 14]), 3), (.pos (.sees 1 5 [6, 12, 13, 14]), 1),
    (.pos (.sees 2 4 [5, 8, 13, 14]), 2), (.pos (.sees 2 5 [6, 12, 13, 14]), 1), (.pos (.sees 3 5 [6, 12, 13, 14]), 1),
    (.pos (.sees 4 4 [5, 8, 13, 14]), 2), (.pos (.sees 10 4 [5, 8, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0897_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [525], [2073], [4177], [655], [1175], [423], [3613], [5205], [], [], [], [], [], [], [], [], [], [], [], [24864], [28736], [28736], [24864], [28736], [28736], [24864], [24864]]

/-- The masks are those of the entries. -/
theorem base1_0897_leafM_ok : base1_0897_leafM = base1_0897_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_0897_plainE : base1_0897.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0897_inj : Function.Injective base1_0897.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0897_ok : Leaf.okPart base1_0897 [] base1_0897_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0897_chunk0 : Leaf.unkPartM base1_0897_leaf base1_0897_leafM (List.take 32 base1_0897_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0897_chunk1 : Leaf.unkPartM base1_0897_leaf base1_0897_leafM (List.take 32 (List.drop 32 base1_0897_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0897_chunk2 : Leaf.unkPartM base1_0897_leaf base1_0897_leafM (List.take 32 (List.drop 64 base1_0897_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0897_chunk3 : Leaf.unkPartM base1_0897_leaf base1_0897_leafM (List.take 32 (List.drop 96 base1_0897_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0897_chunk4 : Leaf.unkPartM base1_0897_leaf base1_0897_leafM (List.take 32 (List.drop 128 base1_0897_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0897_rest : Leaf.restPart base1_0897 base1_0897_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0897_checked : Leaf.check base1_0897 [] base1_0897_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0897) (ok := base1_0897_leaf) (chunks := [(List.take 32 base1_0897_U), (List.take 32 (List.drop 32 base1_0897_U)), (List.take 32 (List.drop 64 base1_0897_U)), (List.take 32 (List.drop 96 base1_0897_U)), (List.take 32 (List.drop 128 base1_0897_U))]) base1_0897_ok rfl ?_ base1_0897_leafM_ok ?_ base1_0897_rest
  · rw [base1_0897_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0897_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0897_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0897_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0897_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0897_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 898. A private group may be empty. -/
def base1_0898 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 4}, {1, 2}, {1, 3}, {2, 5}, {3, 5}, {4, 5}, {2, 3, 4}],
   [8, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0898_nz : NeZero base1_0898.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0898_U : List (Fin base1_0898.n × Fin base1_0898.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (14 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (6 : Fin 15)), ((14 : Fin 15), (7 : Fin 15))]

theorem base1_0898_unknowns : base1_0898.unknownList = base1_0898_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0898_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.total), 1), (.pos (.cap 0), 5), (.pos (.cap 1), 1),
    (.pos (.cap 2), 3), (.pos (.cap 3), 1), (.pos (.cap 4), 1),
    (.pos (.cap 5), 1), (.pos (.cap 6), 1), (.pos (.cap 7), 1),
    (.pos (.cap 9), 1), (.pos (.cap 10), 1), (.pos (.paircap 8 11), 1),
    (.pos (.paircap 8 12), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 5), (.pos (.floor {1, 2} [0, 2, 3, 9]), 1),
    (.pos (.floor {1, 3} [0, 2, 4, 10]), 1), (.pos (.floor {2, 5} [0, 3, 6, 11]), 1), (.pos (.floor {3, 5} [0, 4, 6, 12]), 1),
    (.pos (.floor {4, 5} [0, 5, 6, 13]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 9]), 1), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 10]), 1),
    (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 8]), 1), (.pos (.floor {1, 2, 3, 4} [0, 2, 3, 4, 5, 9, 10, 14]), 1), (.pos (.contact 0 1), 2),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 2),
    (.pos (.nosilent 0 8 1 5), 2), (.pos (.pair 1 6 (none : Option (Fin 15))), 1), (.pos (.nosilent 0 9 2 3), 1),
    (.pos (.nosilent 0 10 2 4), 1), (.pos (.sees 0 2 [3, 9, 11, 14]), 1), (.pos (.sees 0 3 [4, 10, 12, 14]), 1),
    (.pos (.sees 0 4 [5, 8, 13, 14]), 1), (.pos (.sees 0 5 [6, 11, 12, 13]), 2), (.pos (.sees 2 5 [6, 11, 12, 13]), 2),
    (.pos (.sees 6 1 [2, 7, 9, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0898_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [525], [1045], [2121], [4177], [8289], [655], [1175], [423], [17981], [], [], [], [], [], [], [], [], [18952], [21520], [24864], [14400], [14400], [1668]]

/-- The masks are those of the entries. -/
theorem base1_0898_leafM_ok : base1_0898_leafM = base1_0898_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_0898_plainE : base1_0898.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0898_inj : Function.Injective base1_0898.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0898_ok : Leaf.okPart base1_0898 [] base1_0898_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0898_chunk0 : Leaf.unkPartM base1_0898_leaf base1_0898_leafM (List.take 32 base1_0898_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0898_chunk1 : Leaf.unkPartM base1_0898_leaf base1_0898_leafM (List.take 32 (List.drop 32 base1_0898_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0898_chunk2 : Leaf.unkPartM base1_0898_leaf base1_0898_leafM (List.take 32 (List.drop 64 base1_0898_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0898_chunk3 : Leaf.unkPartM base1_0898_leaf base1_0898_leafM (List.take 32 (List.drop 96 base1_0898_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0898_chunk4 : Leaf.unkPartM base1_0898_leaf base1_0898_leafM (List.take 32 (List.drop 128 base1_0898_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0898_rest : Leaf.restPart base1_0898 base1_0898_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0898_checked : Leaf.check base1_0898 [] base1_0898_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0898) (ok := base1_0898_leaf) (chunks := [(List.take 32 base1_0898_U), (List.take 32 (List.drop 32 base1_0898_U)), (List.take 32 (List.drop 64 base1_0898_U)), (List.take 32 (List.drop 96 base1_0898_U)), (List.take 32 (List.drop 128 base1_0898_U))]) base1_0898_ok rfl ?_ base1_0898_leafM_ok ?_ base1_0898_rest
  · rw [base1_0898_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0898_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0898_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0898_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0898_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0898_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 899. A private group may be empty. -/
def base1_0899 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 4}, {1, 2}, {1, 3}, {2, 4}, {3, 5}, {4, 5}, {2, 3, 5}],
   [8, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0899_nz : NeZero base1_0899.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0899_U : List (Fin base1_0899.n × Fin base1_0899.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (14 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((11 : Fin 15), (12 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (11 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (5 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15))]

theorem base1_0899_unknowns : base1_0899.unknownList = base1_0899_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0899_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 1), (.pos (.cap 5), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {1, 3} [0, 2, 4, 10]), 1), (.pos (.floor {4, 5} [0, 5, 6, 13]), 1),
    (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 8]), 1), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9, 11]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 4), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 1 5), 1),
    (.pos (.nosilent 0 10 2 4), 1), (.pos (.sees 0 2 [3, 9, 11, 14]), 1), (.pos (.sees 0 5 [6, 12, 13, 14]), 1),
    (.pos (.sees 2 5 [6, 12, 13, 14]), 1), (.pos (.sees 5 3 [4, 10, 12, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0899_leafM : List (List ℕ) :=
  [[], [], [], [], [1045], [8289], [423], [2605], [], [], [], [], [], [18952], [28736], [28736], [21520]]

/-- The masks are those of the entries. -/
theorem base1_0899_leafM_ok : base1_0899_leafM = base1_0899_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_0899_plainE : base1_0899.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0899_inj : Function.Injective base1_0899.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0899_ok : Leaf.okPart base1_0899 [] base1_0899_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0899_chunk0 : Leaf.unkPartM base1_0899_leaf base1_0899_leafM (List.take 32 base1_0899_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0899_chunk1 : Leaf.unkPartM base1_0899_leaf base1_0899_leafM (List.take 32 (List.drop 32 base1_0899_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0899_chunk2 : Leaf.unkPartM base1_0899_leaf base1_0899_leafM (List.take 32 (List.drop 64 base1_0899_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0899_chunk3 : Leaf.unkPartM base1_0899_leaf base1_0899_leafM (List.take 32 (List.drop 96 base1_0899_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0899_chunk4 : Leaf.unkPartM base1_0899_leaf base1_0899_leafM (List.take 32 (List.drop 128 base1_0899_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0899_rest : Leaf.restPart base1_0899 base1_0899_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0899_checked : Leaf.check base1_0899 [] base1_0899_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0899) (ok := base1_0899_leaf) (chunks := [(List.take 32 base1_0899_U), (List.take 32 (List.drop 32 base1_0899_U)), (List.take 32 (List.drop 64 base1_0899_U)), (List.take 32 (List.drop 96 base1_0899_U)), (List.take 32 (List.drop 128 base1_0899_U))]) base1_0899_ok rfl ?_ base1_0899_leafM_ok ?_ base1_0899_rest
  · rw [base1_0899_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0899_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0899_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0899_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0899_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0899_chunk4

end Erdos151
