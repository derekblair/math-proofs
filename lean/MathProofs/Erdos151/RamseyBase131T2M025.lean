import MathProofs.Erdos151.RamseyClassFast

/-! Representatives 500 to 519 of the count triple (7, 19, 36) at 131 edges.
Every representative is a configuration with one leaf whose certificate the kernel
checks in parts: the entries, the unknowns in chunks (by the values of their positions and
the bit masks of their lists), and the remaining conditions. The unknowns are listed once;
the chunks are cuts of that list. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
representative 500. A private group may be empty. -/
def base2_0500 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {2, 4}, {3, 5}, {4, 5}, {1, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 2, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0500_nz : NeZero base2_0500.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0500_U : List (Fin base2_0500.n × Fin base2_0500.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (7 : Fin 13))]

theorem base2_0500_unknowns : base2_0500.unknownList = base2_0500_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0500_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.total), 2), (.pos (.cap 0), 13), (.pos (.cap 1), 2),
    (.pos (.cap 2), 4), (.pos (.cap 3), 9), (.pos (.cap 4), 3),
    (.pos (.cap 5), 2), (.pos (.cap 6), 2), (.pos (.cap 7), 2),
    (.pos (.cap 9), 2), (.pos (.paircap 8 11), 2), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 13),
    (.pos (.floor {1, 3} [0, 2, 4, 8]), 4), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 4), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7]), 3),
    (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 7, 9]), 2), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8]), 1), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9]), 2),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 9]), 3), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10]), 3), (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 9, 11, 12]), 2),
    (.pos (.contact 0 1), 4), (.pos (.contact 0 2), 2), (.pos (.contact 0 5), 3),
    (.pos (.nosilent 0 7 1 3), 4), (.pos (.pair 2 3 (none : Option (Fin 13))), 1), (.pos (.nosilent 0 8 2 4), 6),
    (.pos (.pair 2 6 (none : Option (Fin 13))), 2), (.pos (.sees 0 4 [5, 9, 11, 12]), 1), (.pos (.sees 0 5 [6, 10, 11, 12]), 8),
    (.pos (.sees 3 1 [2, 8, 12]), 1), (.pos (.sees 3 5 [6, 10, 11, 12]), 4), (.pos (.sees 6 0 [1, 7]), 2),
    (.pos (.sees 10 1 [2, 8, 12]), 2), (.pos (.sees 12 3 [4, 8, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0500_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [277], [143], [155], [683], [285], [557], [569], [1113], [6765], [], [], [], [], [], [], [], [6688], [7232], [4356], [7232], [130], [4356], [1296]]

/-- The masks are those of the entries. -/
theorem base2_0500_leafM_ok : base2_0500_leafM = base2_0500_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base2_0500_plainE : base2_0500.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0500_inj : Function.Injective base2_0500.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0500_ok : Leaf.okPart base2_0500 [] base2_0500_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0500_chunk0 : Leaf.unkPartM base2_0500_leaf base2_0500_leafM (List.take 32 base2_0500_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0500_chunk1 : Leaf.unkPartM base2_0500_leaf base2_0500_leafM (List.take 32 (List.drop 32 base2_0500_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0500_chunk2 : Leaf.unkPartM base2_0500_leaf base2_0500_leafM (List.take 32 (List.drop 64 base2_0500_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0500_chunk3 : Leaf.unkPartM base2_0500_leaf base2_0500_leafM (List.take 32 (List.drop 96 base2_0500_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0500_rest : Leaf.restPart base2_0500 base2_0500_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0500_checked : Leaf.check base2_0500 [] base2_0500_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0500) (ok := base2_0500_leaf) (chunks := [(List.take 32 base2_0500_U), (List.take 32 (List.drop 32 base2_0500_U)), (List.take 32 (List.drop 64 base2_0500_U)), (List.take 32 (List.drop 96 base2_0500_U))]) base2_0500_ok rfl ?_ base2_0500_leafM_ok ?_ base2_0500_rest
  · rw [base2_0500_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0500_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0500_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0500_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0500_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 501. A private group may be empty. -/
def base2_0501 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {1, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0501_nz : NeZero base2_0501.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0501_U : List (Fin base2_0501.n × Fin base2_0501.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base2_0501_unknowns : base2_0501.unknownList = base2_0501_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0501_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 3), 1), (.pos (.cap 4), 1),
    (.pos (.paircap 8 12), 1), (.pos (.floor {4} [0, 5]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 3),
    (.pos (.floor {1, 2} [0, 2, 3]), 1), (.pos (.floor {1, 3} [0, 2, 4, 8]), 1), (.pos (.floor {3, 4} [0, 4, 5, 10]), 1),
    (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 9, 11]), 1), (.pos (.contact 0 1), 2),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 3), 2),
    (.pos (.nosilent 0 8 2 4), 2), (.pos (.sees 0 4 [5, 10, 12, 13]), 1), (.pos (.sees 0 5 [6, 9, 11, 12, 13]), 2),
    (.pos (.sees 3 4 [5, 10, 12, 13]), 1), (.pos (.sees 12 3 [4, 8, 10, 11]), 1), (.pos (.sees 13 3 [4, 8, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0501_leafM : List (List ℕ) :=
  [[], [], [], [], [33], [], [13], [277], [1073], [155], [2649], [], [], [], [], [], [13344], [14912], [13344], [3344], [3344]]

/-- The masks are those of the entries. -/
theorem base2_0501_leafM_ok : base2_0501_leafM = base2_0501_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base2_0501_plainE : base2_0501.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0501_inj : Function.Injective base2_0501.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0501_ok : Leaf.okPart base2_0501 [] base2_0501_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0501_chunk0 : Leaf.unkPartM base2_0501_leaf base2_0501_leafM (List.take 32 base2_0501_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0501_chunk1 : Leaf.unkPartM base2_0501_leaf base2_0501_leafM (List.take 32 (List.drop 32 base2_0501_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0501_chunk2 : Leaf.unkPartM base2_0501_leaf base2_0501_leafM (List.take 32 (List.drop 64 base2_0501_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0501_chunk3 : Leaf.unkPartM base2_0501_leaf base2_0501_leafM (List.take 32 (List.drop 96 base2_0501_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0501_rest : Leaf.restPart base2_0501 base2_0501_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0501_checked : Leaf.check base2_0501 [] base2_0501_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0501) (ok := base2_0501_leaf) (chunks := [(List.take 32 base2_0501_U), (List.take 32 (List.drop 32 base2_0501_U)), (List.take 32 (List.drop 64 base2_0501_U)), (List.take 32 (List.drop 96 base2_0501_U))]) base2_0501_ok rfl ?_ base2_0501_leafM_ok ?_ base2_0501_rest
  · rw [base2_0501_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0501_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0501_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0501_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0501_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 502. A private group may be empty. -/
def base2_0502 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {1, 5}, {2, 3}, {4, 5}, {3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0502_nz : NeZero base2_0502.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0502_U : List (Fin base2_0502.n × Fin base2_0502.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (7 : Fin 13))]

theorem base2_0502_unknowns : base2_0502.unknownList = base2_0502_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0502_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.total), 1), (.pos (.cap 0), 7), (.pos (.cap 1), 1),
    (.pos (.cap 2), 1), (.pos (.cap 3), 5), (.pos (.cap 4), 3),
    (.pos (.cap 5), 1), (.pos (.cap 6), 1), (.pos (.cap 7), 1),
    (.pos (.cap 10), 2), (.pos (.paircap 1 10), 1), (.pos (.paircap 8 11), 1),
    (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 7), (.pos (.floor {1, 3} [0, 2, 4, 8]), 1), (.pos (.floor {2, 4} [0, 3, 5]), 1),
    (.pos (.floor {3, 4} [0, 4, 5]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7, 10]), 3),
    (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 7]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 10]), 2), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 9]), 1),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10]), 1), (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 10, 11, 12]), 1), (.pos (.contact 0 1), 2),
    (.pos (.contact 0 2), 2), (.pos (.contact 0 5), 2), (.pos (.nosilent 0 7 1 3), 2),
    (.pos (.pair 1 6 (none : Option (Fin 13))), 1), (.pos (.nosilent 0 8 2 4), 3), (.pos (.pair 2 5 (none : Option (Fin 13))), 1),
    (.pos (.sees 0 5 [6, 9, 11, 12]), 5), (.pos (.sees 3 1 [2, 8, 9]), 1), (.pos (.sees 3 4 [5, 11, 12]), 1),
    (.pos (.sees 3 5 [6, 9, 11, 12]), 2), (.pos (.sees 4 5 [6, 9, 11, 12]), 1), (.pos (.sees 6 2 [3, 7, 10]), 1),
    (.pos (.sees 9 3 [4, 8, 10, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0502_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [277], [41], [49], [143], [1179], [171], [1309], [589], [1081], [7289], [], [], [], [], [], [], [], [6720], [772], [6176], [6720], [6720], [1160], [5392]]

/-- The masks are those of the entries. -/
theorem base2_0502_leafM_ok : base2_0502_leafM = base2_0502_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base2_0502_plainE : base2_0502.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0502_inj : Function.Injective base2_0502.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0502_ok : Leaf.okPart base2_0502 [] base2_0502_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0502_chunk0 : Leaf.unkPartM base2_0502_leaf base2_0502_leafM (List.take 32 base2_0502_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0502_chunk1 : Leaf.unkPartM base2_0502_leaf base2_0502_leafM (List.take 32 (List.drop 32 base2_0502_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0502_chunk2 : Leaf.unkPartM base2_0502_leaf base2_0502_leafM (List.take 32 (List.drop 64 base2_0502_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0502_chunk3 : Leaf.unkPartM base2_0502_leaf base2_0502_leafM (List.take 32 (List.drop 96 base2_0502_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0502_rest : Leaf.restPart base2_0502 base2_0502_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0502_checked : Leaf.check base2_0502 [] base2_0502_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0502) (ok := base2_0502_leaf) (chunks := [(List.take 32 base2_0502_U), (List.take 32 (List.drop 32 base2_0502_U)), (List.take 32 (List.drop 64 base2_0502_U)), (List.take 32 (List.drop 96 base2_0502_U))]) base2_0502_ok rfl ?_ base2_0502_leafM_ok ?_ base2_0502_rest
  · rw [base2_0502_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0502_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0502_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0502_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0502_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 503. A private group may be empty. -/
def base2_0503 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {1, 5}, {3, 5}, {4, 5}, {2, 3, 4}],
   [7, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0503_nz : NeZero base2_0503.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0503_U : List (Fin base2_0503.n × Fin base2_0503.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (6 : Fin 13)), ((12 : Fin 13), (9 : Fin 13))]

theorem base2_0503_unknowns : base2_0503.unknownList = base2_0503_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0503_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.cap 4), 1), (.pos (.cap 5), 1), (.pos (.cap 6), 1),
    (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 3), (.pos (.floor {1, 3} [0, 2, 4, 8]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1),
    (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 8, 9, 10]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 9, 11]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 12]), 1),
    (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 10, 11, 12]), 1), (.pos (.contact 0 1), 2), (.pos (.contact 0 5), 1),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.nosilent 0 8 2 4), 1), (.pos (.pair 2 5 (none : Option (Fin 13))), 1),
    (.pos (.pair 3 6 (none : Option (Fin 13))), 1), (.pos (.sees 0 2 [3, 7, 12]), 1), (.pos (.sees 0 5 [6, 9, 10, 11]), 1),
    (.pos (.sees 3 1 [2, 8, 9]), 1), (.pos (.sees 4 0 [1, 7]), 1), (.pos (.sees 5 0 [1, 7]), 1),
    (.pos (.sees 6 0 [1, 7]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0503_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [277], [143], [1877], [2661], [4153], [7289], [], [], [], [], [], [], [4232], [3648], [772], [130], [130], [130]]

/-- The masks are those of the entries. -/
theorem base2_0503_leafM_ok : base2_0503_leafM = base2_0503_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base2_0503_plainE : base2_0503.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0503_inj : Function.Injective base2_0503.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0503_ok : Leaf.okPart base2_0503 [] base2_0503_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0503_chunk0 : Leaf.unkPartM base2_0503_leaf base2_0503_leafM (List.take 32 base2_0503_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0503_chunk1 : Leaf.unkPartM base2_0503_leaf base2_0503_leafM (List.take 32 (List.drop 32 base2_0503_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0503_chunk2 : Leaf.unkPartM base2_0503_leaf base2_0503_leafM (List.take 32 (List.drop 64 base2_0503_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0503_chunk3 : Leaf.unkPartM base2_0503_leaf base2_0503_leafM (List.take 32 (List.drop 96 base2_0503_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0503_rest : Leaf.restPart base2_0503 base2_0503_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0503_checked : Leaf.check base2_0503 [] base2_0503_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0503) (ok := base2_0503_leaf) (chunks := [(List.take 32 base2_0503_U), (List.take 32 (List.drop 32 base2_0503_U)), (List.take 32 (List.drop 64 base2_0503_U)), (List.take 32 (List.drop 96 base2_0503_U))]) base2_0503_ok rfl ?_ base2_0503_leafM_ok ?_ base2_0503_rest
  · rw [base2_0503_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0503_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0503_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0503_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0503_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 504. A private group may be empty. -/
def base2_0504 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {1, 5}, {3, 4}, {4, 5}, {2, 3, 5}],
   [7, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0504_nz : NeZero base2_0504.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0504_U : List (Fin base2_0504.n × Fin base2_0504.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (5 : Fin 13))]

theorem base2_0504_unknowns : base2_0504.unknownList = base2_0504_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0504_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.cap 4), 1), (.pos (.cap 5), 1), (.pos (.cap 6), 1),
    (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 3), (.pos (.floor {2, 4} [0, 3, 5]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1),
    (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 8, 10]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 9, 11]), 1), (.pos (.floor {1, 2, 3, 5} [0, 2, 3, 4, 6, 8, 9, 12]), 1),
    (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 10, 11, 12]), 1), (.pos (.contact 0 1), 2), (.pos (.contact 0 4), 1),
    (.pos (.nosilent 0 7 1 3), 2), (.pos (.nosilent 0 8 2 4), 1), (.pos (.sees 0 5 [6, 9, 11, 12]), 1),
    (.pos (.sees 4 0 [1, 7]), 1), (.pos (.sees 5 0 [1, 7]), 1), (.pos (.sees 6 0 [1, 7]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0504_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [41], [143], [1333], [2661], [4957], [7289], [], [], [], [], [6720], [130], [130], [130]]

/-- The masks are those of the entries. -/
theorem base2_0504_leafM_ok : base2_0504_leafM = base2_0504_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base2_0504_plainE : base2_0504.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0504_inj : Function.Injective base2_0504.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0504_ok : Leaf.okPart base2_0504 [] base2_0504_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0504_chunk0 : Leaf.unkPartM base2_0504_leaf base2_0504_leafM (List.take 32 base2_0504_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0504_chunk1 : Leaf.unkPartM base2_0504_leaf base2_0504_leafM (List.take 32 (List.drop 32 base2_0504_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0504_chunk2 : Leaf.unkPartM base2_0504_leaf base2_0504_leafM (List.take 32 (List.drop 64 base2_0504_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0504_chunk3 : Leaf.unkPartM base2_0504_leaf base2_0504_leafM (List.take 32 (List.drop 96 base2_0504_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0504_rest : Leaf.restPart base2_0504 base2_0504_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0504_checked : Leaf.check base2_0504 [] base2_0504_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0504) (ok := base2_0504_leaf) (chunks := [(List.take 32 base2_0504_U), (List.take 32 (List.drop 32 base2_0504_U)), (List.take 32 (List.drop 64 base2_0504_U)), (List.take 32 (List.drop 96 base2_0504_U))]) base2_0504_ok rfl ?_ base2_0504_leafM_ok ?_ base2_0504_rest
  · rw [base2_0504_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0504_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0504_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0504_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0504_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 505. A private group may be empty. -/
def base2_0505 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {1, 5}, {2, 4}, {3, 5}, {4, 5}, {3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0505_nz : NeZero base2_0505.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0505_U : List (Fin base2_0505.n × Fin base2_0505.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base2_0505_unknowns : base2_0505.unknownList = base2_0505_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0505_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.total), 1), (.pos (.cap 0), 4), (.pos (.cap 1), 1),
    (.pos (.cap 2), 1), (.pos (.cap 3), 3), (.pos (.cap 4), 1),
    (.pos (.cap 5), 1), (.pos (.cap 7), 1), (.pos (.cap 10), 1),
    (.pos (.paircap 6 8), 1), (.pos (.paircap 8 12), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 4),
    (.pos (.floor {1, 3} [0, 2, 4, 8]), 1), (.pos (.floor {2, 3} [0, 3, 4]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1),
    (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7]), 1), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 7, 10]), 1), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 10]), 1),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 3), 1), (.pos (.pair 2 3 (none : Option (Fin 14))), 1),
    (.pos (.nosilent 0 8 2 4), 2), (.pos (.sees 0 5 [6, 9, 11, 12, 13]), 3), (.pos (.sees 3 5 [6, 9, 11, 12, 13]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0505_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [277], [25], [143], [155], [1195], [1069], [1081], [], [], [], [], [], [], [14912], [14912]]

/-- The masks are those of the entries. -/
theorem base2_0505_leafM_ok : base2_0505_leafM = base2_0505_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base2_0505_plainE : base2_0505.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0505_inj : Function.Injective base2_0505.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0505_ok : Leaf.okPart base2_0505 [] base2_0505_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0505_chunk0 : Leaf.unkPartM base2_0505_leaf base2_0505_leafM (List.take 32 base2_0505_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0505_chunk1 : Leaf.unkPartM base2_0505_leaf base2_0505_leafM (List.take 32 (List.drop 32 base2_0505_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0505_chunk2 : Leaf.unkPartM base2_0505_leaf base2_0505_leafM (List.take 32 (List.drop 64 base2_0505_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0505_chunk3 : Leaf.unkPartM base2_0505_leaf base2_0505_leafM (List.take 32 (List.drop 96 base2_0505_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0505_chunk4 : Leaf.unkPartM base2_0505_leaf base2_0505_leafM (List.take 32 (List.drop 128 base2_0505_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0505_rest : Leaf.restPart base2_0505 base2_0505_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0505_checked : Leaf.check base2_0505 [] base2_0505_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0505) (ok := base2_0505_leaf) (chunks := [(List.take 32 base2_0505_U), (List.take 32 (List.drop 32 base2_0505_U)), (List.take 32 (List.drop 64 base2_0505_U)), (List.take 32 (List.drop 96 base2_0505_U)), (List.take 32 (List.drop 128 base2_0505_U))]) base2_0505_ok rfl ?_ base2_0505_leafM_ok ?_ base2_0505_rest
  · rw [base2_0505_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0505_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0505_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0505_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0505_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0505_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 506. A private group may be empty. -/
def base2_0506 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {1, 5}, {3, 4}, {3, 5}, {4, 5}, {2, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0506_nz : NeZero base2_0506.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0506_U : List (Fin base2_0506.n × Fin base2_0506.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base2_0506_unknowns : base2_0506.unknownList = base2_0506_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0506_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 2), 1), (.pos (.cap 3), 2),
    (.pos (.cap 4), 1), (.pos (.cap 5), 1), (.pos (.cap 6), 1),
    (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 3), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7]), 1),
    (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 8, 10]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 8, 9, 11]), 1), (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 9, 12, 13]), 1),
    (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 10, 11, 12, 13]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 3), 1),
    (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 3), 1), (.pos (.pair 1 5 (none : Option (Fin 14))), 1),
    (.pos (.pair 1 6 (none : Option (Fin 14))), 1), (.pos (.nosilent 0 8 2 4), 1), (.pos (.sees 0 5 [6, 9, 11, 12, 13]), 1),
    (.pos (.sees 3 1 [2, 8, 9]), 1), (.pos (.sees 3 3 [4, 8, 10, 11]), 1), (.pos (.sees 5 2 [3, 7, 13]), 1),
    (.pos (.sees 6 2 [3, 7, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0506_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [143], [155], [1333], [2901], [12909], [15481], [], [], [], [], [], [], [], [14912], [772], [3344], [8328], [8328]]

/-- The masks are those of the entries. -/
theorem base2_0506_leafM_ok : base2_0506_leafM = base2_0506_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base2_0506_plainE : base2_0506.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0506_inj : Function.Injective base2_0506.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0506_ok : Leaf.okPart base2_0506 [] base2_0506_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0506_chunk0 : Leaf.unkPartM base2_0506_leaf base2_0506_leafM (List.take 32 base2_0506_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0506_chunk1 : Leaf.unkPartM base2_0506_leaf base2_0506_leafM (List.take 32 (List.drop 32 base2_0506_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0506_chunk2 : Leaf.unkPartM base2_0506_leaf base2_0506_leafM (List.take 32 (List.drop 64 base2_0506_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0506_chunk3 : Leaf.unkPartM base2_0506_leaf base2_0506_leafM (List.take 32 (List.drop 96 base2_0506_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0506_rest : Leaf.restPart base2_0506 base2_0506_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0506_checked : Leaf.check base2_0506 [] base2_0506_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0506) (ok := base2_0506_leaf) (chunks := [(List.take 32 base2_0506_U), (List.take 32 (List.drop 32 base2_0506_U)), (List.take 32 (List.drop 64 base2_0506_U)), (List.take 32 (List.drop 96 base2_0506_U))]) base2_0506_ok rfl ?_ base2_0506_leafM_ok ?_ base2_0506_rest
  · rw [base2_0506_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0506_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0506_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0506_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0506_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 507. A private group may be empty. -/
def base2_0507 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {1, 5}, {2, 5}, {3, 4}, {4, 5}, {3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0507_nz : NeZero base2_0507.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0507_U : List (Fin base2_0507.n × Fin base2_0507.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base2_0507_unknowns : base2_0507.unknownList = base2_0507_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0507_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 4), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 2), (.pos (.floor {1, 3} [0, 2, 4, 8]), 1), (.pos (.floor {2, 3} [0, 3, 4]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 11]), 1), (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 3), 2), (.pos (.nosilent 0 8 2 4), 1),
    (.pos (.sees 0 5 [6, 9, 10, 12, 13]), 2), (.pos (.sees 4 0 [1, 7]), 1), (.pos (.sees 4 5 [6, 9, 10, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0507_leafM : List (List ℕ) :=
  [[], [], [33], [], [277], [25], [2097], [], [], [], [], [], [13888], [130], [13888]]

/-- The masks are those of the entries. -/
theorem base2_0507_leafM_ok : base2_0507_leafM = base2_0507_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base2_0507_plainE : base2_0507.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0507_inj : Function.Injective base2_0507.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0507_ok : Leaf.okPart base2_0507 [] base2_0507_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0507_chunk0 : Leaf.unkPartM base2_0507_leaf base2_0507_leafM (List.take 32 base2_0507_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0507_chunk1 : Leaf.unkPartM base2_0507_leaf base2_0507_leafM (List.take 32 (List.drop 32 base2_0507_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0507_chunk2 : Leaf.unkPartM base2_0507_leaf base2_0507_leafM (List.take 32 (List.drop 64 base2_0507_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0507_chunk3 : Leaf.unkPartM base2_0507_leaf base2_0507_leafM (List.take 32 (List.drop 96 base2_0507_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0507_chunk4 : Leaf.unkPartM base2_0507_leaf base2_0507_leafM (List.take 32 (List.drop 128 base2_0507_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0507_rest : Leaf.restPart base2_0507 base2_0507_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0507_checked : Leaf.check base2_0507 [] base2_0507_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0507) (ok := base2_0507_leaf) (chunks := [(List.take 32 base2_0507_U), (List.take 32 (List.drop 32 base2_0507_U)), (List.take 32 (List.drop 64 base2_0507_U)), (List.take 32 (List.drop 96 base2_0507_U)), (List.take 32 (List.drop 128 base2_0507_U))]) base2_0507_ok rfl ?_ base2_0507_leafM_ok ?_ base2_0507_rest
  · rw [base2_0507_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0507_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0507_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0507_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0507_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0507_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 508. A private group may be empty. -/
def base2_0508 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 5}, {2, 3}, {3, 5}, {4, 5}, {1, 3, 4}],
   [7, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0508_nz : NeZero base2_0508.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0508_U : List (Fin base2_0508.n × Fin base2_0508.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (6 : Fin 13)), ((12 : Fin 13), (7 : Fin 13))]

theorem base2_0508_unknowns : base2_0508.unknownList = base2_0508_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0508_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.total), 1), (.pos (.cap 0), 4), (.pos (.cap 1), 1),
    (.pos (.cap 2), 1), (.pos (.cap 3), 3), (.pos (.cap 4), 1),
    (.pos (.cap 5), 1), (.pos (.cap 6), 1), (.pos (.cap 7), 1),
    (.pos (.cap 9), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 4), (.pos (.floor {1, 5} [0, 2, 6, 8]), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7, 9]), 1), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 7]), 1),
    (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 9, 10]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 11]), 1), (.pos (.floor {1, 2, 3, 4} [0, 2, 3, 4, 5, 9, 12]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 3), 1),
    (.pos (.sees 0 3 [4, 9, 10, 12]), 1), (.pos (.sees 0 4 [5, 11, 12]), 1), (.pos (.sees 0 5 [6, 8, 10, 11]), 1),
    (.pos (.sees 3 1 [2, 8, 12]), 1), (.pos (.sees 3 5 [6, 8, 10, 11]), 1), (.pos (.sees 6 0 [1, 7]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0508_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [325], [143], [667], [171], [1625], [2153], [4669], [], [], [], [5648], [6176], [3392], [4356], [3392], [130]]

/-- The masks are those of the entries. -/
theorem base2_0508_leafM_ok : base2_0508_leafM = base2_0508_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base2_0508_plainE : base2_0508.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0508_inj : Function.Injective base2_0508.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0508_ok : Leaf.okPart base2_0508 [] base2_0508_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0508_chunk0 : Leaf.unkPartM base2_0508_leaf base2_0508_leafM (List.take 32 base2_0508_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0508_chunk1 : Leaf.unkPartM base2_0508_leaf base2_0508_leafM (List.take 32 (List.drop 32 base2_0508_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0508_chunk2 : Leaf.unkPartM base2_0508_leaf base2_0508_leafM (List.take 32 (List.drop 64 base2_0508_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0508_chunk3 : Leaf.unkPartM base2_0508_leaf base2_0508_leafM (List.take 32 (List.drop 96 base2_0508_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0508_rest : Leaf.restPart base2_0508 base2_0508_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0508_checked : Leaf.check base2_0508 [] base2_0508_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0508) (ok := base2_0508_leaf) (chunks := [(List.take 32 base2_0508_U), (List.take 32 (List.drop 32 base2_0508_U)), (List.take 32 (List.drop 64 base2_0508_U)), (List.take 32 (List.drop 96 base2_0508_U))]) base2_0508_ok rfl ?_ base2_0508_leafM_ok ?_ base2_0508_rest
  · rw [base2_0508_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0508_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0508_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0508_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0508_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 509. A private group may be empty. -/
def base2_0509 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 5}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {1, 3, 4}],
   [7, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0509_nz : NeZero base2_0509.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0509_U : List (Fin base2_0509.n × Fin base2_0509.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base2_0509_unknowns : base2_0509.unknownList = base2_0509_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0509_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.total), 1), (.pos (.cap 0), 6), (.pos (.cap 1), 1),
    (.pos (.cap 2), 2), (.pos (.cap 3), 4), (.pos (.cap 4), 1),
    (.pos (.cap 5), 1), (.pos (.cap 6), 1), (.pos (.cap 7), 1),
    (.pos (.cap 9), 1), (.pos (.paircap 8 10), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 6),
    (.pos (.floor {1, 4} [0, 2, 5]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 2), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7]), 1),
    (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 7]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4]), 1), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 8, 9]), 2),
    (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 10, 13]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 9, 11]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 9, 12]), 1),
    (.pos (.contact 0 1), 2), (.pos (.nosilent 0 7 1 3), 2), (.pos (.sees 0 3 [4, 10, 11, 13]), 2),
    (.pos (.sees 0 4 [5, 10, 12, 13]), 2), (.pos (.sees 0 5 [6, 8, 9, 11, 12]), 2), (.pos (.sees 3 3 [4, 10, 11, 13]), 1),
    (.pos (.sees 3 4 [5, 10, 12, 13]), 2), (.pos (.sees 6 0 [1, 7]), 1), (.pos (.sees 9 0 [1, 7]), 1),
    (.pos (.sees 11 1 [2, 8, 13]), 1), (.pos (.sees 12 1 [2, 8, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0509_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [37], [143], [155], [171], [29], [845], [9269], [2649], [4713], [], [], [11280], [13344], [6976], [11280], [13344], [130], [130], [8452], [8452]]

/-- The masks are those of the entries. -/
theorem base2_0509_leafM_ok : base2_0509_leafM = base2_0509_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base2_0509_plainE : base2_0509.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0509_inj : Function.Injective base2_0509.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0509_ok : Leaf.okPart base2_0509 [] base2_0509_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0509_chunk0 : Leaf.unkPartM base2_0509_leaf base2_0509_leafM (List.take 32 base2_0509_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0509_chunk1 : Leaf.unkPartM base2_0509_leaf base2_0509_leafM (List.take 32 (List.drop 32 base2_0509_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0509_chunk2 : Leaf.unkPartM base2_0509_leaf base2_0509_leafM (List.take 32 (List.drop 64 base2_0509_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0509_chunk3 : Leaf.unkPartM base2_0509_leaf base2_0509_leafM (List.take 32 (List.drop 96 base2_0509_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0509_rest : Leaf.restPart base2_0509 base2_0509_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0509_checked : Leaf.check base2_0509 [] base2_0509_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0509) (ok := base2_0509_leaf) (chunks := [(List.take 32 base2_0509_U), (List.take 32 (List.drop 32 base2_0509_U)), (List.take 32 (List.drop 64 base2_0509_U)), (List.take 32 (List.drop 96 base2_0509_U))]) base2_0509_ok rfl ?_ base2_0509_leafM_ok ?_ base2_0509_rest
  · rw [base2_0509_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0509_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0509_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0509_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0509_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 510. A private group may be empty. -/
def base2_0510 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 5}, {2, 3}, {3, 4}, {4, 5}, {1, 3, 5}],
   [7, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0510_nz : NeZero base2_0510.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0510_U : List (Fin base2_0510.n × Fin base2_0510.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (7 : Fin 13))]

theorem base2_0510_unknowns : base2_0510.unknownList = base2_0510_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0510_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.total), 1), (.pos (.cap 0), 7), (.pos (.cap 1), 1),
    (.pos (.cap 2), 2), (.pos (.cap 3), 6), (.pos (.cap 4), 2),
    (.pos (.cap 5), 2), (.pos (.cap 6), 1), (.pos (.cap 7), 1),
    (.pos (.cap 9), 2), (.pos (.paircap 8 10), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 7),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 2), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7, 9]), 2), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 7]), 2),
    (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 8, 11]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 9, 10]), 3),
    (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 11]), 1), (.pos (.floor {1, 2, 3, 5} [0, 2, 3, 4, 6, 8, 9, 12]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 3), (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 3), 1),
    (.pos (.pair 1 6 (none : Option (Fin 13))), 1), (.pos (.pair 2 3 (none : Option (Fin 13))), 2), (.pos (.pair 2 5 (none : Option (Fin 13))), 2),
    (.pos (.pair 4 6 (none : Option (Fin 13))), 1), (.pos (.sees 0 3 [4, 9, 10, 12]), 1), (.pos (.sees 0 5 [6, 8, 11, 12]), 4),
    (.pos (.sees 2 3 [4, 9, 10, 12]), 1), (.pos (.sees 3 1 [2, 8, 12]), 1), (.pos (.sees 3 4 [5, 10, 11]), 1),
    (.pos (.sees 3 5 [6, 8, 11, 12]), 3), (.pos (.sees 6 2 [3, 7, 9]), 1), (.pos (.sees 11 3 [4, 9, 10, 12]), 1),
    (.pos (.sees 12 4 [5, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0510_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [143], [667], [171], [541], [2405], [1593], [2153], [4957], [], [], [], [], [], [], [], [], [5648], [6464], [5648], [4356], [3104], [6464], [648], [5648], [3104]]

/-- The masks are those of the entries. -/
theorem base2_0510_leafM_ok : base2_0510_leafM = base2_0510_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base2_0510_plainE : base2_0510.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0510_inj : Function.Injective base2_0510.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0510_ok : Leaf.okPart base2_0510 [] base2_0510_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0510_chunk0 : Leaf.unkPartM base2_0510_leaf base2_0510_leafM (List.take 32 base2_0510_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0510_chunk1 : Leaf.unkPartM base2_0510_leaf base2_0510_leafM (List.take 32 (List.drop 32 base2_0510_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0510_chunk2 : Leaf.unkPartM base2_0510_leaf base2_0510_leafM (List.take 32 (List.drop 64 base2_0510_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0510_chunk3 : Leaf.unkPartM base2_0510_leaf base2_0510_leafM (List.take 32 (List.drop 96 base2_0510_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0510_rest : Leaf.restPart base2_0510 base2_0510_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0510_checked : Leaf.check base2_0510 [] base2_0510_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0510) (ok := base2_0510_leaf) (chunks := [(List.take 32 base2_0510_U), (List.take 32 (List.drop 32 base2_0510_U)), (List.take 32 (List.drop 64 base2_0510_U)), (List.take 32 (List.drop 96 base2_0510_U))]) base2_0510_ok rfl ?_ base2_0510_leafM_ok ?_ base2_0510_rest
  · rw [base2_0510_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0510_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0510_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0510_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0510_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 511. A private group may be empty. -/
def base2_0511 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 5}, {2, 4}, {3, 4}, {3, 5}, {4, 5}, {1, 3, 5}],
   [7, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0511_nz : NeZero base2_0511.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0511_U : List (Fin base2_0511.n × Fin base2_0511.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base2_0511_unknowns : base2_0511.unknownList = base2_0511_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0511_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.total), 1), (.pos (.cap 0), 3), (.pos (.cap 1), 1),
    (.pos (.cap 2), 1), (.pos (.cap 3), 3), (.pos (.cap 4), 1),
    (.pos (.cap 5), 1), (.pos (.cap 7), 1), (.pos (.cap 9), 1),
    (.pos (.paircap 6 10), 1), (.pos (.paircap 8 10), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 3),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7]), 1), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 7, 9]), 1),
    (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 9, 10]), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 4), 1), (.pos (.pair 2 3 (none : Option (Fin 14))), 1), (.pos (.pair 2 4 (none : Option (Fin 14))), 1),
    (.pos (.pair 3 4 (none : Option (Fin 14))), 1), (.pos (.sees 0 5 [6, 8, 11, 12, 13]), 2), (.pos (.sees 3 5 [6, 8, 11, 12, 13]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0511_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [143], [155], [683], [557], [1593], [], [], [], [], [], [14656], [14656]]

/-- The masks are those of the entries. -/
theorem base2_0511_leafM_ok : base2_0511_leafM = base2_0511_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base2_0511_plainE : base2_0511.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0511_inj : Function.Injective base2_0511.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0511_ok : Leaf.okPart base2_0511 [] base2_0511_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0511_chunk0 : Leaf.unkPartM base2_0511_leaf base2_0511_leafM (List.take 32 base2_0511_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0511_chunk1 : Leaf.unkPartM base2_0511_leaf base2_0511_leafM (List.take 32 (List.drop 32 base2_0511_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0511_chunk2 : Leaf.unkPartM base2_0511_leaf base2_0511_leafM (List.take 32 (List.drop 64 base2_0511_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0511_chunk3 : Leaf.unkPartM base2_0511_leaf base2_0511_leafM (List.take 32 (List.drop 96 base2_0511_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0511_chunk4 : Leaf.unkPartM base2_0511_leaf base2_0511_leafM (List.take 32 (List.drop 128 base2_0511_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0511_rest : Leaf.restPart base2_0511 base2_0511_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0511_checked : Leaf.check base2_0511 [] base2_0511_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0511) (ok := base2_0511_leaf) (chunks := [(List.take 32 base2_0511_U), (List.take 32 (List.drop 32 base2_0511_U)), (List.take 32 (List.drop 64 base2_0511_U)), (List.take 32 (List.drop 96 base2_0511_U)), (List.take 32 (List.drop 128 base2_0511_U))]) base2_0511_ok rfl ?_ base2_0511_leafM_ok ?_ base2_0511_rest
  · rw [base2_0511_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0511_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0511_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0511_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0511_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0511_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 512. A private group may be empty. -/
def base2_0512 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 5}, {2, 5}, {3, 4}, {4, 5}, {1, 3, 5}],
   [7, 4, 4, 3, 3, 3, 2, 2, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0512_nz : NeZero base2_0512.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0512_U : List (Fin base2_0512.n × Fin base2_0512.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (7 : Fin 13))]

theorem base2_0512_unknowns : base2_0512.unknownList = base2_0512_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0512_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 4 5), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 1), (.pos (.floor {3, 4} [0, 4, 5, 10]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 3), 1), (.pos (.sees 0 5 [6, 8, 9, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0512_leafM : List (List ℕ) :=
  [[], [], [9], [], [1073], [], [], [], [6976]]

/-- The masks are those of the entries. -/
theorem base2_0512_leafM_ok : base2_0512_leafM = base2_0512_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base2_0512_plainE : base2_0512.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0512_inj : Function.Injective base2_0512.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0512_ok : Leaf.okPart base2_0512 [] base2_0512_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0512_chunk0 : Leaf.unkPartM base2_0512_leaf base2_0512_leafM (List.take 32 base2_0512_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0512_chunk1 : Leaf.unkPartM base2_0512_leaf base2_0512_leafM (List.take 32 (List.drop 32 base2_0512_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0512_chunk2 : Leaf.unkPartM base2_0512_leaf base2_0512_leafM (List.take 32 (List.drop 64 base2_0512_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0512_chunk3 : Leaf.unkPartM base2_0512_leaf base2_0512_leafM (List.take 32 (List.drop 96 base2_0512_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0512_rest : Leaf.restPart base2_0512 base2_0512_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0512_checked : Leaf.check base2_0512 [] base2_0512_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0512) (ok := base2_0512_leaf) (chunks := [(List.take 32 base2_0512_U), (List.take 32 (List.drop 32 base2_0512_U)), (List.take 32 (List.drop 64 base2_0512_U)), (List.take 32 (List.drop 96 base2_0512_U))]) base2_0512_ok rfl ?_ base2_0512_leafM_ok ?_ base2_0512_rest
  · rw [base2_0512_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0512_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0512_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0512_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0512_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 513. A private group may be empty. -/
def base2_0513 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 5}, {2, 3}, {3, 4}, {4, 5}, {3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0513_nz : NeZero base2_0513.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0513_U : List (Fin base2_0513.n × Fin base2_0513.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (7 : Fin 13))]

theorem base2_0513_unknowns : base2_0513.unknownList = base2_0513_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0513_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 1), 1), (.pos (.cap 4), 1),
    (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 1), (.pos (.floor {3, 4} [0, 4, 5, 10]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7, 9]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.pair 1 4 (none : Option (Fin 13))), 1),
    (.pos (.pair 1 6 (none : Option (Fin 13))), 1), (.pos (.pair 2 4 (none : Option (Fin 13))), 1), (.pos (.sees 0 5 [6, 8, 11, 12]), 1),
    (.pos (.sees 1 1 [2, 8]), 1), (.pos (.sees 1 4 [5, 10, 11, 12]), 1), (.pos (.sees 4 5 [6, 8, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0513_leafM : List (List ℕ) :=
  [[], [], [], [], [1073], [667], [], [], [], [], [], [6464], [260], [7200], [6464]]

/-- The masks are those of the entries. -/
theorem base2_0513_leafM_ok : base2_0513_leafM = base2_0513_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base2_0513_plainE : base2_0513.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0513_inj : Function.Injective base2_0513.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0513_ok : Leaf.okPart base2_0513 [] base2_0513_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0513_chunk0 : Leaf.unkPartM base2_0513_leaf base2_0513_leafM (List.take 32 base2_0513_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0513_chunk1 : Leaf.unkPartM base2_0513_leaf base2_0513_leafM (List.take 32 (List.drop 32 base2_0513_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0513_chunk2 : Leaf.unkPartM base2_0513_leaf base2_0513_leafM (List.take 32 (List.drop 64 base2_0513_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0513_chunk3 : Leaf.unkPartM base2_0513_leaf base2_0513_leafM (List.take 32 (List.drop 96 base2_0513_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0513_rest : Leaf.restPart base2_0513 base2_0513_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0513_checked : Leaf.check base2_0513 [] base2_0513_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0513) (ok := base2_0513_leaf) (chunks := [(List.take 32 base2_0513_U), (List.take 32 (List.drop 32 base2_0513_U)), (List.take 32 (List.drop 64 base2_0513_U)), (List.take 32 (List.drop 96 base2_0513_U))]) base2_0513_ok rfl ?_ base2_0513_leafM_ok ?_ base2_0513_rest
  · rw [base2_0513_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0513_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0513_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0513_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0513_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 514. A private group may be empty. -/
def base2_0514 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 5}, {3, 4}, {3, 5}, {4, 5}, {2, 3, 4}],
   [7, 4, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0514_nz : NeZero base2_0514.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0514_U : List (Fin base2_0514.n × Fin base2_0514.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (6 : Fin 13)), ((12 : Fin 13), (8 : Fin 13))]

theorem base2_0514_unknowns : base2_0514.unknownList = base2_0514_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0514_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 10), (.pos (.cap 2), 5), (.pos (.cap 3), 6),
    (.pos (.cap 4), 3), (.pos (.cap 5), 3), (.pos (.cap 6), 3),
    (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 10), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 5), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 7]), 1),
    (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 8]), 2), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 8, 10]), 3), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 8, 11]), 3),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 9, 12]), 1), (.pos (.floor {1, 2, 3, 4} [0, 2, 3, 4, 5, 9, 12]), 2), (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 9, 10, 11, 12]), 3),
    (.pos (.contact 0 1), 4), (.pos (.contact 0 3), 2), (.pos (.contact 0 4), 2),
    (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 3), 4), (.pos (.pair 1 4 (none : Option (Fin 13))), 3),
    (.pos (.pair 1 5 (none : Option (Fin 13))), 2), (.pos (.pair 2 3 (none : Option (Fin 13))), 1), (.pos (.pair 2 4 (none : Option (Fin 13))), 1),
    (.pos (.pair 2 5 (none : Option (Fin 13))), 2), (.pos (.pair 3 6 (none : Option (Fin 13))), 1), (.pos (.sees 0 3 [4, 9, 10, 12]), 2),
    (.pos (.sees 0 4 [5, 9, 11, 12]), 2), (.pos (.sees 0 5 [6, 8, 10, 11]), 2), (.pos (.sees 2 3 [4, 9, 10, 12]), 2),
    (.pos (.sees 2 4 [5, 9, 11, 12]), 1), (.pos (.sees 3 1 [2, 8]), 1), (.pos (.sees 3 5 [6, 8, 10, 11]), 3),
    (.pos (.sees 4 2 [3, 7, 12]), 3), (.pos (.sees 5 2 [3, 7, 12]), 2), (.pos (.sees 6 0 [1, 7]), 3),
    (.pos (.sees 11 1 [2, 8]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0514_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [143], [171], [333], [1365], [2405], [4665], [4669], [7801], [], [], [], [], [], [], [], [], [], [], [], [5648], [6688], [3392], [5648], [6688], [260], [3392], [4232], [4232], [130], [260]]

/-- The masks are those of the entries. -/
theorem base2_0514_leafM_ok : base2_0514_leafM = base2_0514_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base2_0514_plainE : base2_0514.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0514_inj : Function.Injective base2_0514.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0514_ok : Leaf.okPart base2_0514 [] base2_0514_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0514_chunk0 : Leaf.unkPartM base2_0514_leaf base2_0514_leafM (List.take 32 base2_0514_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0514_chunk1 : Leaf.unkPartM base2_0514_leaf base2_0514_leafM (List.take 32 (List.drop 32 base2_0514_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0514_chunk2 : Leaf.unkPartM base2_0514_leaf base2_0514_leafM (List.take 32 (List.drop 64 base2_0514_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0514_chunk3 : Leaf.unkPartM base2_0514_leaf base2_0514_leafM (List.take 32 (List.drop 96 base2_0514_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0514_rest : Leaf.restPart base2_0514 base2_0514_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0514_checked : Leaf.check base2_0514 [] base2_0514_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0514) (ok := base2_0514_leaf) (chunks := [(List.take 32 base2_0514_U), (List.take 32 (List.drop 32 base2_0514_U)), (List.take 32 (List.drop 64 base2_0514_U)), (List.take 32 (List.drop 96 base2_0514_U))]) base2_0514_ok rfl ?_ base2_0514_leafM_ok ?_ base2_0514_rest
  · rw [base2_0514_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0514_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0514_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0514_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0514_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 515. A private group may be empty. -/
def base2_0515 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 5}, {3, 4}, {4, 5}, {2, 3, 5}],
   [7, 4, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0515_nz : NeZero base2_0515.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0515_U : List (Fin base2_0515.n × Fin base2_0515.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((1 : Fin 12), (11 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (7 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((2 : Fin 12), (11 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (8 : Fin 12)), ((3 : Fin 12), (9 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (8 : Fin 12)), ((4 : Fin 12), (10 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (11 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (2 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (10 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (3 : Fin 12)), ((8 : Fin 12), (4 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (7 : Fin 12)), ((8 : Fin 12), (9 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (3 : Fin 12)), ((9 : Fin 12), (6 : Fin 12)), ((9 : Fin 12), (7 : Fin 12)), ((9 : Fin 12), (8 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (4 : Fin 12)), ((10 : Fin 12), (7 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (1 : Fin 12)), ((11 : Fin 12), (2 : Fin 12)), ((11 : Fin 12), (5 : Fin 12))]

theorem base2_0515_unknowns : base2_0515.unknownList = base2_0515_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0515_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.cap 4), 1), (.pos (.cap 5), 1), (.pos (.cap 6), 1),
    (.pos (.paircap 4 5), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 3), (.pos (.floor {3, 4} [0, 4, 5, 9]), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 8, 10]), 1),
    (.pos (.floor {1, 2, 3, 5} [0, 2, 3, 4, 6, 8, 11]), 1), (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 9, 10, 11]), 1), (.pos (.contact 0 1), 2),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 3), 2), (.pos (.pair 3 5 (none : Option (Fin 12))), 1),
    (.pos (.sees 0 5 [6, 8, 10, 11]), 1), (.pos (.sees 4 0 [1, 7]), 1), (.pos (.sees 5 0 [1, 7]), 1),
    (.pos (.sees 6 0 [1, 7]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0515_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [561], [143], [565], [1381], [2397], [3705], [], [], [], [], [3392], [130], [130], [130]]

/-- The masks are those of the entries. -/
theorem base2_0515_leafM_ok : base2_0515_leafM = base2_0515_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base2_0515_plainE : base2_0515.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0515_inj : Function.Injective base2_0515.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0515_ok : Leaf.okPart base2_0515 [] base2_0515_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0515_chunk0 : Leaf.unkPartM base2_0515_leaf base2_0515_leafM (List.take 32 base2_0515_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0515_chunk1 : Leaf.unkPartM base2_0515_leaf base2_0515_leafM (List.take 32 (List.drop 32 base2_0515_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0515_chunk2 : Leaf.unkPartM base2_0515_leaf base2_0515_leafM (List.take 32 (List.drop 64 base2_0515_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0515_chunk3 : Leaf.unkPartM base2_0515_leaf base2_0515_leafM (List.take 32 (List.drop 96 base2_0515_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0515_rest : Leaf.restPart base2_0515 base2_0515_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0515_checked : Leaf.check base2_0515 [] base2_0515_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0515) (ok := base2_0515_leaf) (chunks := [(List.take 32 base2_0515_U), (List.take 32 (List.drop 32 base2_0515_U)), (List.take 32 (List.drop 64 base2_0515_U)), (List.take 32 (List.drop 96 base2_0515_U))]) base2_0515_ok rfl ?_ base2_0515_leafM_ok ?_ base2_0515_rest
  · rw [base2_0515_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0515_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0515_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0515_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0515_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 516. A private group may be empty. -/
def base2_0516 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 5}, {2, 5}, {3, 4}, {3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 2, 2, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0516_nz : NeZero base2_0516.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0516_U : List (Fin base2_0516.n × Fin base2_0516.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((1 : Fin 12), (11 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (7 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((2 : Fin 12), (11 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (8 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (11 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (8 : Fin 12)), ((4 : Fin 12), (9 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (9 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (10 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (2 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (10 : Fin 12)), ((7 : Fin 12), (11 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (3 : Fin 12)), ((8 : Fin 12), (4 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (7 : Fin 12)), ((8 : Fin 12), (10 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (4 : Fin 12)), ((9 : Fin 12), (5 : Fin 12)), ((9 : Fin 12), (10 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (6 : Fin 12)), ((10 : Fin 12), (7 : Fin 12)), ((10 : Fin 12), (8 : Fin 12)), ((10 : Fin 12), (9 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (1 : Fin 12)), ((11 : Fin 12), (2 : Fin 12)), ((11 : Fin 12), (3 : Fin 12)), ((11 : Fin 12), (7 : Fin 12))]

theorem base2_0516_unknowns : base2_0516.unknownList = base2_0516_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0516_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.paircap 4 5), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 2), (.pos (.floor {2, 3} [0, 3, 4]), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 8, 9]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 10]), 1),
    (.pos (.contact 0 1), 1), (.pos (.nosilent 0 7 1 3), 1), (.pos (.sees 0 4 [5, 10, 11]), 1),
    (.pos (.sees 0 5 [6, 8, 9, 11]), 1), (.pos (.sees 3 4 [5, 10, 11]), 1), (.pos (.sees 11 1 [2, 8]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0516_leafM : List (List ℕ) :=
  [[], [], [], [], [], [25], [143], [845], [1077], [], [], [3104], [2880], [3104], [260]]

/-- The masks are those of the entries. -/
theorem base2_0516_leafM_ok : base2_0516_leafM = base2_0516_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base2_0516_plainE : base2_0516.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0516_inj : Function.Injective base2_0516.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0516_ok : Leaf.okPart base2_0516 [] base2_0516_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0516_chunk0 : Leaf.unkPartM base2_0516_leaf base2_0516_leafM (List.take 32 base2_0516_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0516_chunk1 : Leaf.unkPartM base2_0516_leaf base2_0516_leafM (List.take 32 (List.drop 32 base2_0516_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0516_chunk2 : Leaf.unkPartM base2_0516_leaf base2_0516_leafM (List.take 32 (List.drop 64 base2_0516_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0516_chunk3 : Leaf.unkPartM base2_0516_leaf base2_0516_leafM (List.take 32 (List.drop 96 base2_0516_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0516_rest : Leaf.restPart base2_0516 base2_0516_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0516_checked : Leaf.check base2_0516 [] base2_0516_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0516) (ok := base2_0516_leaf) (chunks := [(List.take 32 base2_0516_U), (List.take 32 (List.drop 32 base2_0516_U)), (List.take 32 (List.drop 64 base2_0516_U)), (List.take 32 (List.drop 96 base2_0516_U))]) base2_0516_ok rfl ?_ base2_0516_leafM_ok ?_ base2_0516_rest
  · rw [base2_0516_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0516_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0516_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0516_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0516_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 517. A private group may be empty. -/
def base2_0517 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 2}, {1, 3}, {3, 5}, {4, 5}, {0, 2, 3}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0517_nz : NeZero base2_0517.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0517_U : List (Fin base2_0517.n × Fin base2_0517.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (12 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (6 : Fin 13)), ((12 : Fin 13), (11 : Fin 13))]

theorem base2_0517_unknowns : base2_0517.unknownList = base2_0517_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0517_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 5 6), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.floor {4, 5} [0, 5, 6, 11]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.nosilent 0 8 2 3), 1), (.pos (.sees 0 3 [4, 9, 10, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0517_leafM : List (List ℕ) :=
  [[], [], [9], [2145], [], [], [], [], [5648]]

/-- The masks are those of the entries. -/
theorem base2_0517_leafM_ok : base2_0517_leafM = base2_0517_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base2_0517_plainE : base2_0517.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0517_inj : Function.Injective base2_0517.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0517_ok : Leaf.okPart base2_0517 [] base2_0517_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0517_chunk0 : Leaf.unkPartM base2_0517_leaf base2_0517_leafM (List.take 32 base2_0517_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0517_chunk1 : Leaf.unkPartM base2_0517_leaf base2_0517_leafM (List.take 32 (List.drop 32 base2_0517_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0517_chunk2 : Leaf.unkPartM base2_0517_leaf base2_0517_leafM (List.take 32 (List.drop 64 base2_0517_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0517_chunk3 : Leaf.unkPartM base2_0517_leaf base2_0517_leafM (List.take 32 (List.drop 96 base2_0517_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0517_rest : Leaf.restPart base2_0517 base2_0517_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0517_checked : Leaf.check base2_0517 [] base2_0517_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0517) (ok := base2_0517_leaf) (chunks := [(List.take 32 base2_0517_U), (List.take 32 (List.drop 32 base2_0517_U)), (List.take 32 (List.drop 64 base2_0517_U)), (List.take 32 (List.drop 96 base2_0517_U))]) base2_0517_ok rfl ?_ base2_0517_leafM_ok ?_ base2_0517_rest
  · rw [base2_0517_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0517_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0517_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0517_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0517_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 518. A private group may be empty. -/
def base2_0518 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 2}, {1, 4}, {3, 5}, {4, 5}, {0, 2, 3}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 2, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0518_nz : NeZero base2_0518.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0518_U : List (Fin base2_0518.n × Fin base2_0518.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (12 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (6 : Fin 13)), ((12 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (11 : Fin 13))]

theorem base2_0518_unknowns : base2_0518.unknownList = base2_0518_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0518_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 3), 1), (.pos (.cap 4), 1),
    (.pos (.cap 5), 1), (.pos (.cap 6), 1), (.pos (.floor {3, 4} [0, 4, 5]), 1),
    (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7, 12]), 1), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 8, 9]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10]), 1),
    (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 11]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 10, 11]), 1), (.pos (.contact 0 1), 2),
    (.pos (.contact 0 2), 2), (.pos (.nosilent 0 7 1 3), 2), (.pos (.nosilent 0 8 2 3), 2),
    (.pos (.nosilent 0 9 2 5), 2), (.pos (.sees 0 5 [6, 10, 11]), 1), (.pos (.sees 4 1 [2, 8, 9]), 1),
    (.pos (.sees 5 0 [1, 7, 12]), 1), (.pos (.sees 6 0 [1, 7, 12]), 1), (.pos (.sees 6 1 [2, 8, 9]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0518_leafM : List (List ℕ) :=
  [[], [], [], [], [], [49], [4251], [813], [1113], [2153], [3185], [], [], [], [], [], [3136], [772], [4226], [4226], [772]]

/-- The masks are those of the entries. -/
theorem base2_0518_leafM_ok : base2_0518_leafM = base2_0518_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base2_0518_plainE : base2_0518.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0518_inj : Function.Injective base2_0518.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0518_ok : Leaf.okPart base2_0518 [] base2_0518_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0518_chunk0 : Leaf.unkPartM base2_0518_leaf base2_0518_leafM (List.take 32 base2_0518_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0518_chunk1 : Leaf.unkPartM base2_0518_leaf base2_0518_leafM (List.take 32 (List.drop 32 base2_0518_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0518_chunk2 : Leaf.unkPartM base2_0518_leaf base2_0518_leafM (List.take 32 (List.drop 64 base2_0518_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0518_chunk3 : Leaf.unkPartM base2_0518_leaf base2_0518_leafM (List.take 32 (List.drop 96 base2_0518_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0518_rest : Leaf.restPart base2_0518 base2_0518_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0518_checked : Leaf.check base2_0518 [] base2_0518_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0518) (ok := base2_0518_leaf) (chunks := [(List.take 32 base2_0518_U), (List.take 32 (List.drop 32 base2_0518_U)), (List.take 32 (List.drop 64 base2_0518_U)), (List.take 32 (List.drop 96 base2_0518_U))]) base2_0518_ok rfl ?_ base2_0518_leafM_ok ?_ base2_0518_rest
  · rw [base2_0518_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0518_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0518_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0518_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0518_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 519. A private group may be empty. -/
def base2_0519 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 2}, {1, 5}, {3, 4}, {3, 5}, {4, 5}, {0, 2, 3}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0519_nz : NeZero base2_0519.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0519_U : List (Fin base2_0519.n × Fin base2_0519.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (13 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (12 : Fin 14))]

theorem base2_0519_unknowns : base2_0519.unknownList = base2_0519_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0519_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 7), (.pos (.cap 2), 2), (.pos (.cap 3), 2),
    (.pos (.cap 4), 2), (.pos (.cap 5), 2), (.pos (.cap 6), 2),
    (.pos (.floor {1, 2} [0, 2, 3, 8]), 4), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7, 13]), 2), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 11]), 2),
    (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 9, 12]), 2), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10]), 2), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 10, 11, 12]), 2),
    (.pos (.contact 0 1), 5), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.contact 0 4), 1), (.pos (.contact 0 5), 3), (.pos (.nosilent 0 7 1 3), 5),
    (.pos (.pair 1 5 (none : Option (Fin 14))), 2), (.pos (.pair 1 6 (none : Option (Fin 14))), 2), (.pos (.nosilent 0 8 2 3), 3),
    (.pos (.pair 2 4 (none : Option (Fin 14))), 2), (.pos (.pair 2 5 (none : Option (Fin 14))), 2), (.pos (.sees 0 5 [6, 9, 11, 12]), 3),
    (.pos (.sees 2 0 [1, 7, 13]), 2), (.pos (.sees 3 5 [6, 9, 11, 12]), 2), (.pos (.sees 5 2 [3, 7, 8, 13]), 2),
    (.pos (.sees 6 2 [3, 7, 8, 13]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0519_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [269], [8347], [2645], [4709], [1081], [7281], [], [], [], [], [], [], [], [], [], [], [], [6720], [8322], [6720], [8584], [8584]]

/-- The masks are those of the entries. -/
theorem base2_0519_leafM_ok : base2_0519_leafM = base2_0519_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base2_0519_plainE : base2_0519.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0519_inj : Function.Injective base2_0519.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0519_ok : Leaf.okPart base2_0519 [] base2_0519_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0519_chunk0 : Leaf.unkPartM base2_0519_leaf base2_0519_leafM (List.take 32 base2_0519_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0519_chunk1 : Leaf.unkPartM base2_0519_leaf base2_0519_leafM (List.take 32 (List.drop 32 base2_0519_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0519_chunk2 : Leaf.unkPartM base2_0519_leaf base2_0519_leafM (List.take 32 (List.drop 64 base2_0519_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0519_chunk3 : Leaf.unkPartM base2_0519_leaf base2_0519_leafM (List.take 32 (List.drop 96 base2_0519_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0519_chunk4 : Leaf.unkPartM base2_0519_leaf base2_0519_leafM (List.take 32 (List.drop 128 base2_0519_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0519_rest : Leaf.restPart base2_0519 base2_0519_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0519_checked : Leaf.check base2_0519 [] base2_0519_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0519) (ok := base2_0519_leaf) (chunks := [(List.take 32 base2_0519_U), (List.take 32 (List.drop 32 base2_0519_U)), (List.take 32 (List.drop 64 base2_0519_U)), (List.take 32 (List.drop 96 base2_0519_U)), (List.take 32 (List.drop 128 base2_0519_U))]) base2_0519_ok rfl ?_ base2_0519_leafM_ok ?_ base2_0519_rest
  · rw [base2_0519_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0519_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0519_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0519_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0519_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0519_chunk4

end Erdos151
