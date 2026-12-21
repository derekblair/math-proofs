import MathProofs.Erdos151.RamseyClassFast

/-! Representatives 1860 to 1879 of the count triple (8, 17, 36) at 131 edges.
Every representative is a configuration with one leaf whose certificate the kernel
checks in parts: the entries, the unknowns in chunks (by the values of their positions and
the bit masks of their lists), and the remaining conditions. The unknowns are listed once;
the chunks are cuts of that list. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1860. A private group may be empty. -/
def base1_1860 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 3}, {2, 5}, {4, 5}, {2, 3, 4}],
   [8, 4, 4, 3, 2, 2, 2, 1, 1, 2, 1, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_1860_nz : NeZero base1_1860.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_1860_U : List (Fin base1_1860.n × Fin base1_1860.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (6 : Fin 13))]

theorem base1_1860_unknowns : base1_1860.unknownList = base1_1860_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_1860_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 5 6), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 1), (.pos (.impossibleFloor {1, 3} [0, 2, 4, 9]), 1),
    (.pos (.floor {4, 5} [0, 5, 6, 11]), 1), (.pos (.impossibleFloor {0, 1, 3} [0, 1, 2, 4, 8, 9]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 3), 1), (.pos (.sees 0 3 [4, 8, 9, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_1860_leafM : List (List ℕ) :=
  [[], [], [9], [], [], [], [2145], [], [], [], [], [4880]]

/-- The masks are those of the entries. -/
theorem base1_1860_leafM_ok : base1_1860_leafM = base1_1860_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_1860_plainE : base1_1860.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_1860_inj : Function.Injective base1_1860.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_1860_ok : Leaf.okPart base1_1860 [] base1_1860_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_1860_chunk0 : Leaf.unkPartM base1_1860_leaf base1_1860_leafM (List.take 32 base1_1860_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_1860_chunk1 : Leaf.unkPartM base1_1860_leaf base1_1860_leafM (List.take 32 (List.drop 32 base1_1860_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_1860_chunk2 : Leaf.unkPartM base1_1860_leaf base1_1860_leafM (List.take 32 (List.drop 64 base1_1860_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_1860_chunk3 : Leaf.unkPartM base1_1860_leaf base1_1860_leafM (List.take 32 (List.drop 96 base1_1860_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_1860_rest : Leaf.restPart base1_1860 base1_1860_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_1860_checked : Leaf.check base1_1860 [] base1_1860_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_1860) (ok := base1_1860_leaf) (chunks := [(List.take 32 base1_1860_U), (List.take 32 (List.drop 32 base1_1860_U)), (List.take 32 (List.drop 64 base1_1860_U)), (List.take 32 (List.drop 96 base1_1860_U))]) base1_1860_ok rfl ?_ base1_1860_leafM_ok ?_ base1_1860_rest
  · rw [base1_1860_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1860_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1860_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1860_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_1860_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1861. A private group may be empty. -/
def base1_1861 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 3}, {2, 4}, {3, 5}, {4, 5}, {2, 4, 5}],
   [8, 4, 4, 3, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_1861_nz : NeZero base1_1861.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_1861_U : List (Fin base1_1861.n × Fin base1_1861.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base1_1861_unknowns : base1_1861.unknownList = base1_1861_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_1861_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {2} [0, 3]), 1), (.pos (.floor {5} [0, 6]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 1), (.pos (.impossibleFloor {1, 3} [0, 2, 4, 9]), 1),
    (.pos (.impossibleFloor {0, 1, 3} [0, 1, 2, 4, 8, 9]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.sees 0 3 [4, 8, 9, 11]), 1), (.pos (.sees 0 4 [5, 10, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_1861_leafM : List (List ℕ) :=
  [[], [9], [65], [], [], [], [], [], [], [], [2832], [13344]]

/-- The masks are those of the entries. -/
theorem base1_1861_leafM_ok : base1_1861_leafM = base1_1861_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_1861_plainE : base1_1861.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_1861_inj : Function.Injective base1_1861.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_1861_ok : Leaf.okPart base1_1861 [] base1_1861_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_1861_chunk0 : Leaf.unkPartM base1_1861_leaf base1_1861_leafM (List.take 32 base1_1861_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_1861_chunk1 : Leaf.unkPartM base1_1861_leaf base1_1861_leafM (List.take 32 (List.drop 32 base1_1861_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_1861_chunk2 : Leaf.unkPartM base1_1861_leaf base1_1861_leafM (List.take 32 (List.drop 64 base1_1861_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_1861_chunk3 : Leaf.unkPartM base1_1861_leaf base1_1861_leafM (List.take 32 (List.drop 96 base1_1861_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_1861_chunk4 : Leaf.unkPartM base1_1861_leaf base1_1861_leafM (List.take 32 (List.drop 128 base1_1861_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_1861_rest : Leaf.restPart base1_1861 base1_1861_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_1861_checked : Leaf.check base1_1861 [] base1_1861_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_1861) (ok := base1_1861_leaf) (chunks := [(List.take 32 base1_1861_U), (List.take 32 (List.drop 32 base1_1861_U)), (List.take 32 (List.drop 64 base1_1861_U)), (List.take 32 (List.drop 96 base1_1861_U)), (List.take 32 (List.drop 128 base1_1861_U))]) base1_1861_ok rfl ?_ base1_1861_leafM_ok ?_ base1_1861_rest
  · rw [base1_1861_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1861_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1861_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1861_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1861_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_1861_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1862. A private group may be empty. -/
def base1_1862 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 3}, {2, 4}, {2, 5}, {4, 5}, {3, 4, 5}],
   [8, 4, 4, 3, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_1862_nz : NeZero base1_1862.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_1862_U : List (Fin base1_1862.n × Fin base1_1862.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base1_1862_unknowns : base1_1862.unknownList = base1_1862_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_1862_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 3), 1), (.pos (.cap 5), 1),
    (.pos (.cap 6), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 2), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 2),
    (.pos (.impossibleFloor {1, 3} [0, 2, 4, 9]), 2), (.pos (.floor {2, 4} [0, 3, 5, 10]), 1), (.pos (.floor {2, 5} [0, 3, 6, 11]), 1),
    (.pos (.floor {4, 5} [0, 5, 6, 12]), 1), (.pos (.impossibleFloor {0, 1, 3} [0, 1, 2, 4, 8, 9]), 2), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 10, 11, 12]), 1),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 2), (.pos (.pair 1 3 (some 7 : Option (Fin 14))), 1),
    (.pos (.nosilent 0 7 1 3), 2), (.pos (.pair 2 3 (none : Option (Fin 14))), 1), (.pos (.sees 0 3 [4, 8, 9, 13]), 2),
    (.pos (.sees 3 3 [4, 8, 9, 13]), 1), (.pos (.sees 5 0 [1, 7, 8]), 1), (.pos (.sees 5 1 [2, 9]), 1),
    (.pos (.sees 6 0 [1, 7, 8]), 1), (.pos (.sees 6 1 [2, 9]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_1862_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [1065], [2121], [4193], [], [7273], [], [], [], [], [], [8976], [8976], [386], [516], [386], [516]]

/-- The masks are those of the entries. -/
theorem base1_1862_leafM_ok : base1_1862_leafM = base1_1862_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_1862_plainE : base1_1862.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_1862_inj : Function.Injective base1_1862.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_1862_ok : Leaf.okPart base1_1862 [] base1_1862_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_1862_chunk0 : Leaf.unkPartM base1_1862_leaf base1_1862_leafM (List.take 32 base1_1862_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_1862_chunk1 : Leaf.unkPartM base1_1862_leaf base1_1862_leafM (List.take 32 (List.drop 32 base1_1862_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_1862_chunk2 : Leaf.unkPartM base1_1862_leaf base1_1862_leafM (List.take 32 (List.drop 64 base1_1862_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_1862_chunk3 : Leaf.unkPartM base1_1862_leaf base1_1862_leafM (List.take 32 (List.drop 96 base1_1862_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_1862_chunk4 : Leaf.unkPartM base1_1862_leaf base1_1862_leafM (List.take 32 (List.drop 128 base1_1862_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_1862_rest : Leaf.restPart base1_1862 base1_1862_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_1862_checked : Leaf.check base1_1862 [] base1_1862_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_1862) (ok := base1_1862_leaf) (chunks := [(List.take 32 base1_1862_U), (List.take 32 (List.drop 32 base1_1862_U)), (List.take 32 (List.drop 64 base1_1862_U)), (List.take 32 (List.drop 96 base1_1862_U)), (List.take 32 (List.drop 128 base1_1862_U))]) base1_1862_ok rfl ?_ base1_1862_leafM_ok ?_ base1_1862_rest
  · rw [base1_1862_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1862_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1862_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1862_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1862_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_1862_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1863. A private group may be empty. -/
def base1_1863 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 3}, {2, 3}, {2, 5}, {4, 5}, {1, 3, 4}],
   [8, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_1863_nz : NeZero base1_1863.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_1863_U : List (Fin base1_1863.n × Fin base1_1863.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (13 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (11 : Fin 14))]

theorem base1_1863_unknowns : base1_1863.unknownList = base1_1863_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_1863_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 5 6), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 1), (.pos (.floor {4, 5} [0, 5, 6, 12]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 3), 1),
    (.pos (.sees 0 3 [4, 8, 9, 10, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_1863_leafM : List (List ℕ) :=
  [[], [], [9], [], [], [4193], [], [], [], [10000]]

/-- The masks are those of the entries. -/
theorem base1_1863_leafM_ok : base1_1863_leafM = base1_1863_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_1863_plainE : base1_1863.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_1863_inj : Function.Injective base1_1863.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_1863_ok : Leaf.okPart base1_1863 [] base1_1863_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_1863_chunk0 : Leaf.unkPartM base1_1863_leaf base1_1863_leafM (List.take 32 base1_1863_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_1863_chunk1 : Leaf.unkPartM base1_1863_leaf base1_1863_leafM (List.take 32 (List.drop 32 base1_1863_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_1863_chunk2 : Leaf.unkPartM base1_1863_leaf base1_1863_leafM (List.take 32 (List.drop 64 base1_1863_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_1863_chunk3 : Leaf.unkPartM base1_1863_leaf base1_1863_leafM (List.take 32 (List.drop 96 base1_1863_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_1863_chunk4 : Leaf.unkPartM base1_1863_leaf base1_1863_leafM (List.take 32 (List.drop 128 base1_1863_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_1863_rest : Leaf.restPart base1_1863 base1_1863_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_1863_checked : Leaf.check base1_1863 [] base1_1863_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_1863) (ok := base1_1863_leaf) (chunks := [(List.take 32 base1_1863_U), (List.take 32 (List.drop 32 base1_1863_U)), (List.take 32 (List.drop 64 base1_1863_U)), (List.take 32 (List.drop 96 base1_1863_U)), (List.take 32 (List.drop 128 base1_1863_U))]) base1_1863_ok rfl ?_ base1_1863_leafM_ok ?_ base1_1863_rest
  · rw [base1_1863_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1863_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1863_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1863_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1863_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_1863_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1864. A private group may be empty. -/
def base1_1864 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 3}, {2, 4}, {2, 5}, {3, 5}, {4, 5}, {1, 3, 4}],
   [8, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_1864_nz : NeZero base1_1864.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_1864_U : List (Fin base1_1864.n × Fin base1_1864.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (14 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (14 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (6 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (11 : Fin 15))]

theorem base1_1864_unknowns : base1_1864.unknownList = base1_1864_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_1864_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 6), (.pos (.cap 3), 1), (.pos (.cap 4), 1),
    (.pos (.cap 5), 1), (.pos (.cap 6), 1), (.pos (.floor {0} [0, 1]), 2),
    (.pos (.floor {2} [0, 3]), 3), (.pos (.floor {4} [0, 5]), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 6),
    (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 6), (.pos (.floor {1, 3} [0, 2, 4, 9]), 1), (.pos (.floor {2, 4} [0, 3, 5, 10]), 1),
    (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7, 8]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 12]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 10, 11, 13]), 1),
    (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 12, 13]), 1), (.pos (.contact 0 1), 3), (.pos (.contact 0 2), 5),
    (.pos (.contact 0 6), 3), (.pos (.nosilent 0 7 1 3), 5), (.pos (.nosilent 0 8 1 4), 2),
    (.pos (.nosilent 0 9 2 4), 2), (.pos (.sees 0 3 [4, 8, 9, 12, 14]), 3), (.pos (.sees 0 4 [5, 10, 13, 14]), 3),
    (.pos (.sees 0 5 [6, 11, 12, 13]), 1), (.pos (.sees 3 1 [2, 9, 14]), 1), (.pos (.sees 5 0 [1, 7, 8]), 1),
    (.pos (.sees 5 1 [2, 9, 14]), 1), (.pos (.sees 6 0 [1, 7, 8]), 1), (.pos (.sees 6 1 [2, 9, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_1864_leafM : List (List ℕ) :=
  [[], [], [], [], [], [3], [9], [33], [], [], [533], [1065], [411], [6233], [11369], [12401], [], [], [], [], [], [], [21264], [25632], [14400], [16900], [386], [16900], [386], [16900]]

/-- The masks are those of the entries. -/
theorem base1_1864_leafM_ok : base1_1864_leafM = base1_1864_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_1864_plainE : base1_1864.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_1864_inj : Function.Injective base1_1864.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_1864_ok : Leaf.okPart base1_1864 [] base1_1864_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_1864_chunk0 : Leaf.unkPartM base1_1864_leaf base1_1864_leafM (List.take 32 base1_1864_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_1864_chunk1 : Leaf.unkPartM base1_1864_leaf base1_1864_leafM (List.take 32 (List.drop 32 base1_1864_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_1864_chunk2 : Leaf.unkPartM base1_1864_leaf base1_1864_leafM (List.take 32 (List.drop 64 base1_1864_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_1864_chunk3 : Leaf.unkPartM base1_1864_leaf base1_1864_leafM (List.take 32 (List.drop 96 base1_1864_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_1864_chunk4 : Leaf.unkPartM base1_1864_leaf base1_1864_leafM (List.take 32 (List.drop 128 base1_1864_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_1864_rest : Leaf.restPart base1_1864 base1_1864_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_1864_checked : Leaf.check base1_1864 [] base1_1864_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_1864) (ok := base1_1864_leaf) (chunks := [(List.take 32 base1_1864_U), (List.take 32 (List.drop 32 base1_1864_U)), (List.take 32 (List.drop 64 base1_1864_U)), (List.take 32 (List.drop 96 base1_1864_U)), (List.take 32 (List.drop 128 base1_1864_U))]) base1_1864_ok rfl ?_ base1_1864_leafM_ok ?_ base1_1864_rest
  · rw [base1_1864_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1864_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1864_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1864_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1864_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_1864_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1865. A private group may be empty. -/
def base1_1865 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 3}, {2, 5}, {3, 4}, {4, 5}, {1, 3, 4}],
   [8, 4, 4, 3, 2, 2, 2, 1, 1, 1, 2, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_1865_nz : NeZero base1_1865.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_1865_U : List (Fin base1_1865.n × Fin base1_1865.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (10 : Fin 14))]

theorem base1_1865_unknowns : base1_1865.unknownList = base1_1865_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_1865_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 6), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 1),
    (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 1), (.pos (.floor {2, 5} [0, 3, 6, 10]), 1), (.pos (.floor {4, 5} [0, 5, 6, 12]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 3), 1),
    (.pos (.pair 1 6 (none : Option (Fin 14))), 1), (.pos (.pair 2 6 (none : Option (Fin 14))), 1), (.pos (.sees 0 3 [4, 8, 9, 11, 13]), 1),
    (.pos (.sees 6 3 [4, 8, 9, 11, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_1865_leafM : List (List ℕ) :=
  [[], [], [], [], [1097], [4193], [], [], [], [], [], [11024], [11024]]

/-- The masks are those of the entries. -/
theorem base1_1865_leafM_ok : base1_1865_leafM = base1_1865_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_1865_plainE : base1_1865.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_1865_inj : Function.Injective base1_1865.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_1865_ok : Leaf.okPart base1_1865 [] base1_1865_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_1865_chunk0 : Leaf.unkPartM base1_1865_leaf base1_1865_leafM (List.take 32 base1_1865_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_1865_chunk1 : Leaf.unkPartM base1_1865_leaf base1_1865_leafM (List.take 32 (List.drop 32 base1_1865_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_1865_chunk2 : Leaf.unkPartM base1_1865_leaf base1_1865_leafM (List.take 32 (List.drop 64 base1_1865_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_1865_chunk3 : Leaf.unkPartM base1_1865_leaf base1_1865_leafM (List.take 32 (List.drop 96 base1_1865_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_1865_chunk4 : Leaf.unkPartM base1_1865_leaf base1_1865_leafM (List.take 32 (List.drop 128 base1_1865_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_1865_rest : Leaf.restPart base1_1865 base1_1865_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_1865_checked : Leaf.check base1_1865 [] base1_1865_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_1865) (ok := base1_1865_leaf) (chunks := [(List.take 32 base1_1865_U), (List.take 32 (List.drop 32 base1_1865_U)), (List.take 32 (List.drop 64 base1_1865_U)), (List.take 32 (List.drop 96 base1_1865_U)), (List.take 32 (List.drop 128 base1_1865_U))]) base1_1865_ok rfl ?_ base1_1865_leafM_ok ?_ base1_1865_rest
  · rw [base1_1865_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1865_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1865_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1865_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1865_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_1865_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1866. A private group may be empty. -/
def base1_1866 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 3}, {1, 4}, {2, 3}, {4, 5}, {2, 3, 5}],
   [8, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_1866_nz : NeZero base1_1866.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_1866_U : List (Fin base1_1866.n × Fin base1_1866.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (10 : Fin 14))]

theorem base1_1866_unknowns : base1_1866.unknownList = base1_1866_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_1866_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 5 6), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 1), (.pos (.floor {4, 5} [0, 5, 6, 12]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 3), 1),
    (.pos (.nosilent 0 10 2 5), 1), (.pos (.sees 0 3 [4, 8, 9, 11, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_1866_leafM : List (List ℕ) :=
  [[], [], [9], [], [], [4193], [], [], [], [], [11024]]

/-- The masks are those of the entries. -/
theorem base1_1866_leafM_ok : base1_1866_leafM = base1_1866_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_1866_plainE : base1_1866.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_1866_inj : Function.Injective base1_1866.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_1866_ok : Leaf.okPart base1_1866 [] base1_1866_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_1866_chunk0 : Leaf.unkPartM base1_1866_leaf base1_1866_leafM (List.take 32 base1_1866_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_1866_chunk1 : Leaf.unkPartM base1_1866_leaf base1_1866_leafM (List.take 32 (List.drop 32 base1_1866_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_1866_chunk2 : Leaf.unkPartM base1_1866_leaf base1_1866_leafM (List.take 32 (List.drop 64 base1_1866_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_1866_chunk3 : Leaf.unkPartM base1_1866_leaf base1_1866_leafM (List.take 32 (List.drop 96 base1_1866_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_1866_chunk4 : Leaf.unkPartM base1_1866_leaf base1_1866_leafM (List.take 32 (List.drop 128 base1_1866_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_1866_rest : Leaf.restPart base1_1866 base1_1866_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_1866_checked : Leaf.check base1_1866 [] base1_1866_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_1866) (ok := base1_1866_leaf) (chunks := [(List.take 32 base1_1866_U), (List.take 32 (List.drop 32 base1_1866_U)), (List.take 32 (List.drop 64 base1_1866_U)), (List.take 32 (List.drop 96 base1_1866_U)), (List.take 32 (List.drop 128 base1_1866_U))]) base1_1866_ok rfl ?_ base1_1866_leafM_ok ?_ base1_1866_rest
  · rw [base1_1866_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1866_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1866_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1866_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1866_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_1866_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1867. A private group may be empty. -/
def base1_1867 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 3}, {1, 4}, {2, 3}, {3, 5}, {4, 5}, {2, 4, 5}],
   [8, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_1867_nz : NeZero base1_1867.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_1867_U : List (Fin base1_1867.n × Fin base1_1867.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((11 : Fin 15), (13 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (11 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (9 : Fin 15))]

theorem base1_1867_unknowns : base1_1867.unknownList = base1_1867_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_1867_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {2} [0, 3]), 1), (.pos (.floor {5} [0, 6]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 3), 1), (.pos (.sees 0 3 [4, 8, 9, 11, 12]), 1),
    (.pos (.sees 0 4 [5, 10, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_1867_leafM : List (List ℕ) :=
  [[], [9], [65], [], [], [], [], [], [6928], [25632]]

/-- The masks are those of the entries. -/
theorem base1_1867_leafM_ok : base1_1867_leafM = base1_1867_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_1867_plainE : base1_1867.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_1867_inj : Function.Injective base1_1867.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_1867_ok : Leaf.okPart base1_1867 [] base1_1867_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_1867_chunk0 : Leaf.unkPartM base1_1867_leaf base1_1867_leafM (List.take 32 base1_1867_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_1867_chunk1 : Leaf.unkPartM base1_1867_leaf base1_1867_leafM (List.take 32 (List.drop 32 base1_1867_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_1867_chunk2 : Leaf.unkPartM base1_1867_leaf base1_1867_leafM (List.take 32 (List.drop 64 base1_1867_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_1867_chunk3 : Leaf.unkPartM base1_1867_leaf base1_1867_leafM (List.take 32 (List.drop 96 base1_1867_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_1867_chunk4 : Leaf.unkPartM base1_1867_leaf base1_1867_leafM (List.take 32 (List.drop 128 base1_1867_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_1867_rest : Leaf.restPart base1_1867 base1_1867_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_1867_checked : Leaf.check base1_1867 [] base1_1867_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_1867) (ok := base1_1867_leaf) (chunks := [(List.take 32 base1_1867_U), (List.take 32 (List.drop 32 base1_1867_U)), (List.take 32 (List.drop 64 base1_1867_U)), (List.take 32 (List.drop 96 base1_1867_U)), (List.take 32 (List.drop 128 base1_1867_U))]) base1_1867_ok rfl ?_ base1_1867_leafM_ok ?_ base1_1867_rest
  · rw [base1_1867_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1867_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1867_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1867_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1867_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_1867_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1868. A private group may be empty. -/
def base1_1868 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 3}, {1, 4}, {2, 3}, {2, 5}, {4, 5}, {3, 4, 5}],
   [8, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_1868_nz : NeZero base1_1868.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_1868_U : List (Fin base1_1868.n × Fin base1_1868.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((11 : Fin 15), (13 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (11 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (7 : Fin 15))]

theorem base1_1868_unknowns : base1_1868.unknownList = base1_1868_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_1868_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 10), (.pos (.cap 1), 3), (.pos (.cap 2), 2),
    (.pos (.cap 3), 3), (.pos (.cap 4), 3), (.pos (.cap 6), 1),
    (.pos (.paircap 5 6), 2), (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 10), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 10),
    (.pos (.floor {0, 3} [0, 1, 4, 8]), 1), (.pos (.floor {1, 3} [0, 2, 4, 9]), 1), (.pos (.floor {1, 4} [0, 2, 5, 10]), 1),
    (.pos (.floor {2, 3} [0, 3, 4, 11]), 1), (.pos (.floor {2, 5} [0, 3, 6, 12]), 3), (.pos (.floor {4, 5} [0, 5, 6, 13]), 2),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 2), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 8, 9]), 2), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7, 8, 11]), 3),
    (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 7, 12]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9, 11]), 2), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 10, 13]), 1),
    (.pos (.contact 0 1), 4), (.pos (.contact 0 2), 3), (.pos (.contact 0 5), 3),
    (.pos (.nosilent 0 7 1 3), 3), (.pos (.nosilent 0 8 1 4), 1), (.pos (.pair 1 5 (none : Option (Fin 15))), 2),
    (.pos (.pair 1 6 (none : Option (Fin 15))), 1), (.pos (.pair 2 3 (none : Option (Fin 15))), 1), (.pos (.nosilent 0 9 2 4), 2),
    (.pos (.nosilent 0 10 2 5), 5), (.pos (.pair 2 6 (none : Option (Fin 15))), 1), (.pos (.sees 0 2 [3, 7, 11, 12]), 1),
    (.pos (.sees 0 3 [4, 8, 9, 11, 14]), 3), (.pos (.sees 0 4 [5, 10, 13, 14]), 3), (.pos (.sees 0 5 [6, 12, 13, 14]), 4),
    (.pos (.sees 1 1 [2, 9, 10]), 1), (.pos (.sees 1 4 [5, 10, 13, 14]), 1), (.pos (.sees 1 5 [6, 12, 13, 14]), 2),
    (.pos (.sees 2 5 [6, 12, 13, 14]), 1), (.pos (.sees 3 4 [5, 10, 13, 14]), 3), (.pos (.sees 4 5 [6, 12, 13, 14]), 3),
    (.pos (.sees 6 3 [4, 8, 9, 11, 14]), 1), (.pos (.sees 14 1 [2, 9, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_1868_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [275], [533], [1061], [2073], [4169], [8289], [143], [791], [2459], [4299], [2589], [9317], [], [], [], [], [], [], [], [], [], [], [], [6280], [19216], [25632], [28736], [1540], [25632], [28736], [28736], [25632], [28736], [19216], [1540]]

/-- The masks are those of the entries. -/
theorem base1_1868_leafM_ok : base1_1868_leafM = base1_1868_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_1868_plainE : base1_1868.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_1868_inj : Function.Injective base1_1868.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_1868_ok : Leaf.okPart base1_1868 [] base1_1868_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_1868_chunk0 : Leaf.unkPartM base1_1868_leaf base1_1868_leafM (List.take 32 base1_1868_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_1868_chunk1 : Leaf.unkPartM base1_1868_leaf base1_1868_leafM (List.take 32 (List.drop 32 base1_1868_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_1868_chunk2 : Leaf.unkPartM base1_1868_leaf base1_1868_leafM (List.take 32 (List.drop 64 base1_1868_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_1868_chunk3 : Leaf.unkPartM base1_1868_leaf base1_1868_leafM (List.take 32 (List.drop 96 base1_1868_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_1868_chunk4 : Leaf.unkPartM base1_1868_leaf base1_1868_leafM (List.take 32 (List.drop 128 base1_1868_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_1868_rest : Leaf.restPart base1_1868 base1_1868_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_1868_checked : Leaf.check base1_1868 [] base1_1868_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_1868) (ok := base1_1868_leaf) (chunks := [(List.take 32 base1_1868_U), (List.take 32 (List.drop 32 base1_1868_U)), (List.take 32 (List.drop 64 base1_1868_U)), (List.take 32 (List.drop 96 base1_1868_U)), (List.take 32 (List.drop 128 base1_1868_U))]) base1_1868_ok rfl ?_ base1_1868_leafM_ok ?_ base1_1868_rest
  · rw [base1_1868_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1868_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1868_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1868_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1868_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_1868_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1869. A private group may be empty. -/
def base1_1869 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 3}, {1, 4}, {2, 5}, {3, 5}, {4, 5}, {2, 3, 4}],
   [8, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_1869_nz : NeZero base1_1869.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_1869_U : List (Fin base1_1869.n × Fin base1_1869.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (14 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (6 : Fin 15))]

theorem base1_1869_unknowns : base1_1869.unknownList = base1_1869_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_1869_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 6), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 2), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 2), (.pos (.floor {2, 5} [0, 3, 6, 11]), 1),
    (.pos (.floor {3, 5} [0, 4, 6, 12]), 1), (.pos (.floor {4, 5} [0, 5, 6, 13]), 1), (.pos (.contact 0 1), 2),
    (.pos (.contact 0 2), 2), (.pos (.nosilent 0 7 1 3), 2), (.pos (.nosilent 0 8 1 4), 1),
    (.pos (.nosilent 0 9 2 4), 1), (.pos (.nosilent 0 10 2 5), 1), (.pos (.sees 0 3 [4, 8, 9, 12, 14]), 1),
    (.pos (.sees 0 4 [5, 10, 13, 14]), 1), (.pos (.sees 6 0 [1, 7, 8]), 1), (.pos (.sees 6 1 [2, 9, 10]), 1),
    (.pos (.sees 14 5 [6, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_1869_leafM : List (List ℕ) :=
  [[], [], [9], [], [], [2121], [4177], [8289], [], [], [], [], [], [], [21264], [25632], [386], [1540], [14400]]

/-- The masks are those of the entries. -/
theorem base1_1869_leafM_ok : base1_1869_leafM = base1_1869_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_1869_plainE : base1_1869.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_1869_inj : Function.Injective base1_1869.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_1869_ok : Leaf.okPart base1_1869 [] base1_1869_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_1869_chunk0 : Leaf.unkPartM base1_1869_leaf base1_1869_leafM (List.take 32 base1_1869_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_1869_chunk1 : Leaf.unkPartM base1_1869_leaf base1_1869_leafM (List.take 32 (List.drop 32 base1_1869_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_1869_chunk2 : Leaf.unkPartM base1_1869_leaf base1_1869_leafM (List.take 32 (List.drop 64 base1_1869_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_1869_chunk3 : Leaf.unkPartM base1_1869_leaf base1_1869_leafM (List.take 32 (List.drop 96 base1_1869_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_1869_chunk4 : Leaf.unkPartM base1_1869_leaf base1_1869_leafM (List.take 32 (List.drop 128 base1_1869_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_1869_rest : Leaf.restPart base1_1869 base1_1869_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_1869_checked : Leaf.check base1_1869 [] base1_1869_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_1869) (ok := base1_1869_leaf) (chunks := [(List.take 32 base1_1869_U), (List.take 32 (List.drop 32 base1_1869_U)), (List.take 32 (List.drop 64 base1_1869_U)), (List.take 32 (List.drop 96 base1_1869_U)), (List.take 32 (List.drop 128 base1_1869_U))]) base1_1869_ok rfl ?_ base1_1869_leafM_ok ?_ base1_1869_rest
  · rw [base1_1869_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1869_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1869_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1869_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1869_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_1869_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1870. A private group may be empty. -/
def base1_1870 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 3}, {1, 4}, {2, 4}, {3, 5}, {4, 5}, {2, 3, 5}],
   [8, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_1870_nz : NeZero base1_1870.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_1870_U : List (Fin base1_1870.n × Fin base1_1870.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (14 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((10 : Fin 15), (14 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (12 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (11 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (5 : Fin 15)), ((14 : Fin 15), (10 : Fin 15))]

theorem base1_1870_unknowns : base1_1870.unknownList = base1_1870_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_1870_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {2} [0, 3]), 1), (.pos (.floor {5} [0, 6]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 3), 1), (.pos (.sees 0 3 [4, 8, 9, 12, 14]), 1),
    (.pos (.sees 0 4 [5, 10, 11, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_1870_leafM : List (List ℕ) :=
  [[], [9], [65], [], [], [], [], [], [21264], [11296]]

/-- The masks are those of the entries. -/
theorem base1_1870_leafM_ok : base1_1870_leafM = base1_1870_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_1870_plainE : base1_1870.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_1870_inj : Function.Injective base1_1870.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_1870_ok : Leaf.okPart base1_1870 [] base1_1870_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_1870_chunk0 : Leaf.unkPartM base1_1870_leaf base1_1870_leafM (List.take 32 base1_1870_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_1870_chunk1 : Leaf.unkPartM base1_1870_leaf base1_1870_leafM (List.take 32 (List.drop 32 base1_1870_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_1870_chunk2 : Leaf.unkPartM base1_1870_leaf base1_1870_leafM (List.take 32 (List.drop 64 base1_1870_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_1870_chunk3 : Leaf.unkPartM base1_1870_leaf base1_1870_leafM (List.take 32 (List.drop 96 base1_1870_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_1870_chunk4 : Leaf.unkPartM base1_1870_leaf base1_1870_leafM (List.take 32 (List.drop 128 base1_1870_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_1870_rest : Leaf.restPart base1_1870 base1_1870_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_1870_checked : Leaf.check base1_1870 [] base1_1870_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_1870) (ok := base1_1870_leaf) (chunks := [(List.take 32 base1_1870_U), (List.take 32 (List.drop 32 base1_1870_U)), (List.take 32 (List.drop 64 base1_1870_U)), (List.take 32 (List.drop 96 base1_1870_U)), (List.take 32 (List.drop 128 base1_1870_U))]) base1_1870_ok rfl ?_ base1_1870_leafM_ok ?_ base1_1870_rest
  · rw [base1_1870_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1870_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1870_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1870_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1870_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_1870_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1871. A private group may be empty. -/
def base1_1871 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 3}, {1, 4}, {2, 5}, {3, 4}, {4, 5}, {2, 3, 5}],
   [8, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_1871_nz : NeZero base1_1871.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_1871_U : List (Fin base1_1871.n × Fin base1_1871.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (14 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (14 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((11 : Fin 15), (12 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (6 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (11 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (5 : Fin 15)), ((14 : Fin 15), (10 : Fin 15))]

theorem base1_1871_unknowns : base1_1871.unknownList = base1_1871_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_1871_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.floor {2} [0, 3]), 2), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.floor {4} [0, 5]), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 2), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 2),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 2), (.pos (.contact 0 6), 1),
    (.pos (.nosilent 0 7 1 3), 2), (.pos (.nosilent 0 8 1 4), 1), (.pos (.nosilent 0 9 2 4), 1),
    (.pos (.nosilent 0 10 2 5), 1), (.pos (.sees 0 3 [4, 8, 9, 12, 14]), 1), (.pos (.sees 0 4 [5, 10, 12, 13]), 1),
    (.pos (.sees 0 5 [6, 11, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_1871_leafM : List (List ℕ) :=
  [[], [9], [17], [33], [], [], [], [], [], [], [], [], [], [21264], [13344], [26688]]

/-- The masks are those of the entries. -/
theorem base1_1871_leafM_ok : base1_1871_leafM = base1_1871_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_1871_plainE : base1_1871.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_1871_inj : Function.Injective base1_1871.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_1871_ok : Leaf.okPart base1_1871 [] base1_1871_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_1871_chunk0 : Leaf.unkPartM base1_1871_leaf base1_1871_leafM (List.take 32 base1_1871_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_1871_chunk1 : Leaf.unkPartM base1_1871_leaf base1_1871_leafM (List.take 32 (List.drop 32 base1_1871_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_1871_chunk2 : Leaf.unkPartM base1_1871_leaf base1_1871_leafM (List.take 32 (List.drop 64 base1_1871_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_1871_chunk3 : Leaf.unkPartM base1_1871_leaf base1_1871_leafM (List.take 32 (List.drop 96 base1_1871_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_1871_chunk4 : Leaf.unkPartM base1_1871_leaf base1_1871_leafM (List.take 32 (List.drop 128 base1_1871_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_1871_rest : Leaf.restPart base1_1871 base1_1871_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_1871_checked : Leaf.check base1_1871 [] base1_1871_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_1871) (ok := base1_1871_leaf) (chunks := [(List.take 32 base1_1871_U), (List.take 32 (List.drop 32 base1_1871_U)), (List.take 32 (List.drop 64 base1_1871_U)), (List.take 32 (List.drop 96 base1_1871_U)), (List.take 32 (List.drop 128 base1_1871_U))]) base1_1871_ok rfl ?_ base1_1871_leafM_ok ?_ base1_1871_rest
  · rw [base1_1871_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1871_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1871_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1871_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1871_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_1871_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1872. A private group may be empty. -/
def base1_1872 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 3}, {1, 4}, {2, 4}, {3, 5}, {4, 5}, {2, 4, 5}],
   [8, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_1872_nz : NeZero base1_1872.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_1872_U : List (Fin base1_1872.n × Fin base1_1872.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (12 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (11 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (9 : Fin 15))]

theorem base1_1872_unknowns : base1_1872.unknownList = base1_1872_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_1872_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 4 6), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 1), (.pos (.floor {3, 5} [0, 4, 6, 12]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 3), 1),
    (.pos (.nosilent 0 8 1 4), 1), (.pos (.nosilent 0 9 2 4), 1), (.pos (.sees 0 4 [5, 10, 11, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_1872_leafM : List (List ℕ) :=
  [[], [], [9], [], [], [4177], [], [], [], [], [], [27680]]

/-- The masks are those of the entries. -/
theorem base1_1872_leafM_ok : base1_1872_leafM = base1_1872_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_1872_plainE : base1_1872.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_1872_inj : Function.Injective base1_1872.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_1872_ok : Leaf.okPart base1_1872 [] base1_1872_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_1872_chunk0 : Leaf.unkPartM base1_1872_leaf base1_1872_leafM (List.take 32 base1_1872_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_1872_chunk1 : Leaf.unkPartM base1_1872_leaf base1_1872_leafM (List.take 32 (List.drop 32 base1_1872_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_1872_chunk2 : Leaf.unkPartM base1_1872_leaf base1_1872_leafM (List.take 32 (List.drop 64 base1_1872_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_1872_chunk3 : Leaf.unkPartM base1_1872_leaf base1_1872_leafM (List.take 32 (List.drop 96 base1_1872_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_1872_chunk4 : Leaf.unkPartM base1_1872_leaf base1_1872_leafM (List.take 32 (List.drop 128 base1_1872_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_1872_rest : Leaf.restPart base1_1872 base1_1872_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_1872_checked : Leaf.check base1_1872 [] base1_1872_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_1872) (ok := base1_1872_leaf) (chunks := [(List.take 32 base1_1872_U), (List.take 32 (List.drop 32 base1_1872_U)), (List.take 32 (List.drop 64 base1_1872_U)), (List.take 32 (List.drop 96 base1_1872_U)), (List.take 32 (List.drop 128 base1_1872_U))]) base1_1872_ok rfl ?_ base1_1872_leafM_ok ?_ base1_1872_rest
  · rw [base1_1872_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1872_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1872_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1872_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1872_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_1872_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1873. A private group may be empty. -/
def base1_1873 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 3}, {1, 4}, {2, 4}, {2, 5}, {3, 5}, {4, 5}, {3, 4, 5}],
   [8, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_1873_nz : NeZero base1_1873.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_1873_U : List (Fin base1_1873.n × Fin base1_1873.n) :=
  [((0 : Fin 16), (0 : Fin 16)), ((0 : Fin 16), (1 : Fin 16)), ((0 : Fin 16), (2 : Fin 16)), ((0 : Fin 16), (3 : Fin 16)), ((0 : Fin 16), (4 : Fin 16)), ((0 : Fin 16), (5 : Fin 16)), ((0 : Fin 16), (6 : Fin 16)), ((0 : Fin 16), (7 : Fin 16)), ((0 : Fin 16), (8 : Fin 16)), ((0 : Fin 16), (9 : Fin 16)), ((0 : Fin 16), (10 : Fin 16)), ((0 : Fin 16), (11 : Fin 16)), ((0 : Fin 16), (12 : Fin 16)), ((0 : Fin 16), (13 : Fin 16)), ((0 : Fin 16), (14 : Fin 16)), ((0 : Fin 16), (15 : Fin 16)), ((1 : Fin 16), (0 : Fin 16)), ((1 : Fin 16), (2 : Fin 16)), ((1 : Fin 16), (3 : Fin 16)), ((1 : Fin 16), (4 : Fin 16)), ((1 : Fin 16), (5 : Fin 16)), ((1 : Fin 16), (6 : Fin 16)), ((1 : Fin 16), (9 : Fin 16)), ((1 : Fin 16), (10 : Fin 16)), ((1 : Fin 16), (11 : Fin 16)), ((1 : Fin 16), (12 : Fin 16)), ((1 : Fin 16), (13 : Fin 16)), ((1 : Fin 16), (14 : Fin 16)), ((1 : Fin 16), (15 : Fin 16)), ((2 : Fin 16), (0 : Fin 16)), ((2 : Fin 16), (1 : Fin 16)), ((2 : Fin 16), (3 : Fin 16)), ((2 : Fin 16), (4 : Fin 16)), ((2 : Fin 16), (5 : Fin 16)), ((2 : Fin 16), (6 : Fin 16)), ((2 : Fin 16), (7 : Fin 16)), ((2 : Fin 16), (8 : Fin 16)), ((2 : Fin 16), (11 : Fin 16)), ((2 : Fin 16), (12 : Fin 16)), ((2 : Fin 16), (13 : Fin 16)), ((2 : Fin 16), (14 : Fin 16)), ((2 : Fin 16), (15 : Fin 16)), ((3 : Fin 16), (0 : Fin 16)), ((3 : Fin 16), (1 : Fin 16)), ((3 : Fin 16), (2 : Fin 16)), ((3 : Fin 16), (4 : Fin 16)), ((3 : Fin 16), (5 : Fin 16)), ((3 : Fin 16), (6 : Fin 16)), ((3 : Fin 16), (8 : Fin 16)), ((3 : Fin 16), (9 : Fin 16)), ((3 : Fin 16), (10 : Fin 16)), ((3 : Fin 16), (13 : Fin 16)), ((3 : Fin 16), (14 : Fin 16)), ((3 : Fin 16), (15 : Fin 16)), ((4 : Fin 16), (0 : Fin 16)), ((4 : Fin 16), (1 : Fin 16)), ((4 : Fin 16), (2 : Fin 16)), ((4 : Fin 16), (3 : Fin 16)), ((4 : Fin 16), (5 : Fin 16)), ((4 : Fin 16), (6 : Fin 16)), ((4 : Fin 16), (7 : Fin 16)), ((4 : Fin 16), (10 : Fin 16)), ((4 : Fin 16), (11 : Fin 16)), ((4 : Fin 16), (12 : Fin 16)), ((4 : Fin 16), (14 : Fin 16)), ((5 : Fin 16), (0 : Fin 16)), ((5 : Fin 16), (1 : Fin 16)), ((5 : Fin 16), (2 : Fin 16)), ((5 : Fin 16), (3 : Fin 16)), ((5 : Fin 16), (4 : Fin 16)), ((5 : Fin 16), (6 : Fin 16)), ((5 : Fin 16), (7 : Fin 16)), ((5 : Fin 16), (8 : Fin 16)), ((5 : Fin 16), (9 : Fin 16)), ((5 : Fin 16), (12 : Fin 16)), ((5 : Fin 16), (13 : Fin 16)), ((6 : Fin 16), (0 : Fin 16)), ((6 : Fin 16), (1 : Fin 16)), ((6 : Fin 16), (2 : Fin 16)), ((6 : Fin 16), (3 : Fin 16)), ((6 : Fin 16), (4 : Fin 16)), ((6 : Fin 16), (5 : Fin 16)), ((6 : Fin 16), (7 : Fin 16)), ((6 : Fin 16), (8 : Fin 16)), ((6 : Fin 16), (9 : Fin 16)), ((6 : Fin 16), (10 : Fin 16)), ((6 : Fin 16), (11 : Fin 16)), ((7 : Fin 16), (0 : Fin 16)), ((7 : Fin 16), (2 : Fin 16)), ((7 : Fin 16), (4 : Fin 16)), ((7 : Fin 16), (5 : Fin 16)), ((7 : Fin 16), (6 : Fin 16)), ((7 : Fin 16), (9 : Fin 16)), ((7 : Fin 16), (10 : Fin 16)), ((7 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (14 : Fin 16)), ((7 : Fin 16), (15 : Fin 16)), ((8 : Fin 16), (0 : Fin 16)), ((8 : Fin 16), (2 : Fin 16)), ((8 : Fin 16), (3 : Fin 16)), ((8 : Fin 16), (5 : Fin 16)), ((8 : Fin 16), (6 : Fin 16)), ((8 : Fin 16), (10 : Fin 16)), ((8 : Fin 16), (11 : Fin 16)), ((8 : Fin 16), (12 : Fin 16)), ((8 : Fin 16), (14 : Fin 16)), ((9 : Fin 16), (0 : Fin 16)), ((9 : Fin 16), (1 : Fin 16)), ((9 : Fin 16), (3 : Fin 16)), ((9 : Fin 16), (5 : Fin 16)), ((9 : Fin 16), (6 : Fin 16)), ((9 : Fin 16), (7 : Fin 16)), ((9 : Fin 16), (11 : Fin 16)), ((9 : Fin 16), (12 : Fin 16)), ((9 : Fin 16), (14 : Fin 16)), ((10 : Fin 16), (0 : Fin 16)), ((10 : Fin 16), (1 : Fin 16)), ((10 : Fin 16), (3 : Fin 16)), ((10 : Fin 16), (4 : Fin 16)), ((10 : Fin 16), (6 : Fin 16)), ((10 : Fin 16), (7 : Fin 16)), ((10 : Fin 16), (8 : Fin 16)), ((10 : Fin 16), (12 : Fin 16)), ((10 : Fin 16), (13 : Fin 16)), ((11 : Fin 16), (0 : Fin 16)), ((11 : Fin 16), (1 : Fin 16)), ((11 : Fin 16), (2 : Fin 16)), ((11 : Fin 16), (4 : Fin 16)), ((11 : Fin 16), (6 : Fin 16)), ((11 : Fin 16), (8 : Fin 16)), ((11 : Fin 16), (9 : Fin 16)), ((11 : Fin 16), (13 : Fin 16)), ((12 : Fin 16), (0 : Fin 16)), ((12 : Fin 16), (1 : Fin 16)), ((12 : Fin 16), (2 : Fin 16)), ((12 : Fin 16), (4 : Fin 16)), ((12 : Fin 16), (5 : Fin 16)), ((12 : Fin 16), (8 : Fin 16)), ((12 : Fin 16), (9 : Fin 16)), ((12 : Fin 16), (10 : Fin 16)), ((13 : Fin 16), (0 : Fin 16)), ((13 : Fin 16), (1 : Fin 16)), ((13 : Fin 16), (2 : Fin 16)), ((13 : Fin 16), (3 : Fin 16)), ((13 : Fin 16), (5 : Fin 16)), ((13 : Fin 16), (7 : Fin 16)), ((13 : Fin 16), (10 : Fin 16)), ((13 : Fin 16), (11 : Fin 16)), ((14 : Fin 16), (0 : Fin 16)), ((14 : Fin 16), (1 : Fin 16)), ((14 : Fin 16), (2 : Fin 16)), ((14 : Fin 16), (3 : Fin 16)), ((14 : Fin 16), (4 : Fin 16)), ((14 : Fin 16), (7 : Fin 16)), ((14 : Fin 16), (8 : Fin 16)), ((14 : Fin 16), (9 : Fin 16)), ((15 : Fin 16), (0 : Fin 16)), ((15 : Fin 16), (1 : Fin 16)), ((15 : Fin 16), (2 : Fin 16)), ((15 : Fin 16), (3 : Fin 16)), ((15 : Fin 16), (7 : Fin 16))]

theorem base1_1873_unknowns : base1_1873.unknownList = base1_1873_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_1873_leaf : List (Row 16 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 3), 1), (.pos (.cap 4), 1),
    (.pos (.paircap 7 14), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 2), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 2),
    (.pos (.floor {1, 3} [0, 2, 4, 9]), 1), (.pos (.floor {2, 4} [0, 3, 5, 11]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7, 8]), 1),
    (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 12, 13]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.nosilent 0 8 1 4), 1), (.pos (.nosilent 0 9 2 4), 1),
    (.pos (.nosilent 0 10 2 5), 1), (.pos (.sees 0 4 [5, 10, 11, 14, 15]), 1), (.pos (.sees 0 5 [6, 12, 13, 14, 15]), 1),
    (.pos (.sees 3 1 [2, 9, 10]), 1), (.pos (.sees 4 4 [5, 10, 11, 14, 15]), 1), (.pos (.sees 14 2 [3, 7, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_1873_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [533], [2089], [411], [12377], [], [], [], [], [], [], [52256], [61504], [1540], [52256], [6280]]

/-- The masks are those of the entries. -/
theorem base1_1873_leafM_ok : base1_1873_leafM = base1_1873_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_1873_plainE : base1_1873.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_1873_inj : Function.Injective base1_1873.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_1873_ok : Leaf.okPart base1_1873 [] base1_1873_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_1873_chunk0 : Leaf.unkPartM base1_1873_leaf base1_1873_leafM (List.take 32 base1_1873_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_1873_chunk1 : Leaf.unkPartM base1_1873_leaf base1_1873_leafM (List.take 32 (List.drop 32 base1_1873_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_1873_chunk2 : Leaf.unkPartM base1_1873_leaf base1_1873_leafM (List.take 32 (List.drop 64 base1_1873_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_1873_chunk3 : Leaf.unkPartM base1_1873_leaf base1_1873_leafM (List.take 32 (List.drop 96 base1_1873_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_1873_chunk4 : Leaf.unkPartM base1_1873_leaf base1_1873_leafM (List.take 32 (List.drop 128 base1_1873_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 5. -/
theorem base1_1873_chunk5 : Leaf.unkPartM base1_1873_leaf base1_1873_leafM (List.take 32 (List.drop 160 base1_1873_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_1873_rest : Leaf.restPart base1_1873 base1_1873_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_1873_checked : Leaf.check base1_1873 [] base1_1873_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_1873) (ok := base1_1873_leaf) (chunks := [(List.take 32 base1_1873_U), (List.take 32 (List.drop 32 base1_1873_U)), (List.take 32 (List.drop 64 base1_1873_U)), (List.take 32 (List.drop 96 base1_1873_U)), (List.take 32 (List.drop 128 base1_1873_U)), (List.take 32 (List.drop 160 base1_1873_U))]) base1_1873_ok rfl ?_ base1_1873_leafM_ok ?_ base1_1873_rest
  · rw [base1_1873_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1873_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1873_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1873_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1873_chunk3
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1873_chunk4
    rcases List.mem_singleton.mp hc with rfl
    exact base1_1873_chunk5

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1874. A private group may be empty. -/
def base1_1874 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 3}, {1, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {2, 4, 5}],
   [8, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_1874_nz : NeZero base1_1874.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_1874_U : List (Fin base1_1874.n × Fin base1_1874.n) :=
  [((0 : Fin 16), (0 : Fin 16)), ((0 : Fin 16), (1 : Fin 16)), ((0 : Fin 16), (2 : Fin 16)), ((0 : Fin 16), (3 : Fin 16)), ((0 : Fin 16), (4 : Fin 16)), ((0 : Fin 16), (5 : Fin 16)), ((0 : Fin 16), (6 : Fin 16)), ((0 : Fin 16), (7 : Fin 16)), ((0 : Fin 16), (8 : Fin 16)), ((0 : Fin 16), (9 : Fin 16)), ((0 : Fin 16), (10 : Fin 16)), ((0 : Fin 16), (11 : Fin 16)), ((0 : Fin 16), (12 : Fin 16)), ((0 : Fin 16), (13 : Fin 16)), ((0 : Fin 16), (14 : Fin 16)), ((0 : Fin 16), (15 : Fin 16)), ((1 : Fin 16), (0 : Fin 16)), ((1 : Fin 16), (2 : Fin 16)), ((1 : Fin 16), (3 : Fin 16)), ((1 : Fin 16), (4 : Fin 16)), ((1 : Fin 16), (5 : Fin 16)), ((1 : Fin 16), (6 : Fin 16)), ((1 : Fin 16), (9 : Fin 16)), ((1 : Fin 16), (10 : Fin 16)), ((1 : Fin 16), (11 : Fin 16)), ((1 : Fin 16), (12 : Fin 16)), ((1 : Fin 16), (13 : Fin 16)), ((1 : Fin 16), (14 : Fin 16)), ((1 : Fin 16), (15 : Fin 16)), ((2 : Fin 16), (0 : Fin 16)), ((2 : Fin 16), (1 : Fin 16)), ((2 : Fin 16), (3 : Fin 16)), ((2 : Fin 16), (4 : Fin 16)), ((2 : Fin 16), (5 : Fin 16)), ((2 : Fin 16), (6 : Fin 16)), ((2 : Fin 16), (7 : Fin 16)), ((2 : Fin 16), (8 : Fin 16)), ((2 : Fin 16), (11 : Fin 16)), ((2 : Fin 16), (12 : Fin 16)), ((2 : Fin 16), (13 : Fin 16)), ((2 : Fin 16), (14 : Fin 16)), ((2 : Fin 16), (15 : Fin 16)), ((3 : Fin 16), (0 : Fin 16)), ((3 : Fin 16), (1 : Fin 16)), ((3 : Fin 16), (2 : Fin 16)), ((3 : Fin 16), (4 : Fin 16)), ((3 : Fin 16), (5 : Fin 16)), ((3 : Fin 16), (6 : Fin 16)), ((3 : Fin 16), (8 : Fin 16)), ((3 : Fin 16), (9 : Fin 16)), ((3 : Fin 16), (10 : Fin 16)), ((3 : Fin 16), (12 : Fin 16)), ((3 : Fin 16), (13 : Fin 16)), ((3 : Fin 16), (14 : Fin 16)), ((4 : Fin 16), (0 : Fin 16)), ((4 : Fin 16), (1 : Fin 16)), ((4 : Fin 16), (2 : Fin 16)), ((4 : Fin 16), (3 : Fin 16)), ((4 : Fin 16), (5 : Fin 16)), ((4 : Fin 16), (6 : Fin 16)), ((4 : Fin 16), (7 : Fin 16)), ((4 : Fin 16), (10 : Fin 16)), ((4 : Fin 16), (11 : Fin 16)), ((4 : Fin 16), (14 : Fin 16)), ((4 : Fin 16), (15 : Fin 16)), ((5 : Fin 16), (0 : Fin 16)), ((5 : Fin 16), (1 : Fin 16)), ((5 : Fin 16), (2 : Fin 16)), ((5 : Fin 16), (3 : Fin 16)), ((5 : Fin 16), (4 : Fin 16)), ((5 : Fin 16), (6 : Fin 16)), ((5 : Fin 16), (7 : Fin 16)), ((5 : Fin 16), (8 : Fin 16)), ((5 : Fin 16), (9 : Fin 16)), ((5 : Fin 16), (11 : Fin 16)), ((5 : Fin 16), (13 : Fin 16)), ((6 : Fin 16), (0 : Fin 16)), ((6 : Fin 16), (1 : Fin 16)), ((6 : Fin 16), (2 : Fin 16)), ((6 : Fin 16), (3 : Fin 16)), ((6 : Fin 16), (4 : Fin 16)), ((6 : Fin 16), (5 : Fin 16)), ((6 : Fin 16), (7 : Fin 16)), ((6 : Fin 16), (8 : Fin 16)), ((6 : Fin 16), (9 : Fin 16)), ((6 : Fin 16), (10 : Fin 16)), ((6 : Fin 16), (12 : Fin 16)), ((7 : Fin 16), (0 : Fin 16)), ((7 : Fin 16), (2 : Fin 16)), ((7 : Fin 16), (4 : Fin 16)), ((7 : Fin 16), (5 : Fin 16)), ((7 : Fin 16), (6 : Fin 16)), ((7 : Fin 16), (9 : Fin 16)), ((7 : Fin 16), (10 : Fin 16)), ((7 : Fin 16), (12 : Fin 16)), ((7 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (14 : Fin 16)), ((8 : Fin 16), (0 : Fin 16)), ((8 : Fin 16), (2 : Fin 16)), ((8 : Fin 16), (3 : Fin 16)), ((8 : Fin 16), (5 : Fin 16)), ((8 : Fin 16), (6 : Fin 16)), ((8 : Fin 16), (10 : Fin 16)), ((8 : Fin 16), (11 : Fin 16)), ((8 : Fin 16), (14 : Fin 16)), ((8 : Fin 16), (15 : Fin 16)), ((9 : Fin 16), (0 : Fin 16)), ((9 : Fin 16), (1 : Fin 16)), ((9 : Fin 16), (3 : Fin 16)), ((9 : Fin 16), (5 : Fin 16)), ((9 : Fin 16), (6 : Fin 16)), ((9 : Fin 16), (7 : Fin 16)), ((9 : Fin 16), (11 : Fin 16)), ((9 : Fin 16), (14 : Fin 16)), ((9 : Fin 16), (15 : Fin 16)), ((10 : Fin 16), (0 : Fin 16)), ((10 : Fin 16), (1 : Fin 16)), ((10 : Fin 16), (3 : Fin 16)), ((10 : Fin 16), (4 : Fin 16)), ((10 : Fin 16), (6 : Fin 16)), ((10 : Fin 16), (7 : Fin 16)), ((10 : Fin 16), (8 : Fin 16)), ((10 : Fin 16), (11 : Fin 16)), ((10 : Fin 16), (13 : Fin 16)), ((11 : Fin 16), (0 : Fin 16)), ((11 : Fin 16), (1 : Fin 16)), ((11 : Fin 16), (2 : Fin 16)), ((11 : Fin 16), (4 : Fin 16)), ((11 : Fin 16), (5 : Fin 16)), ((11 : Fin 16), (8 : Fin 16)), ((11 : Fin 16), (9 : Fin 16)), ((11 : Fin 16), (10 : Fin 16)), ((11 : Fin 16), (12 : Fin 16)), ((12 : Fin 16), (0 : Fin 16)), ((12 : Fin 16), (1 : Fin 16)), ((12 : Fin 16), (2 : Fin 16)), ((12 : Fin 16), (3 : Fin 16)), ((12 : Fin 16), (6 : Fin 16)), ((12 : Fin 16), (7 : Fin 16)), ((12 : Fin 16), (11 : Fin 16)), ((13 : Fin 16), (0 : Fin 16)), ((13 : Fin 16), (1 : Fin 16)), ((13 : Fin 16), (2 : Fin 16)), ((13 : Fin 16), (3 : Fin 16)), ((13 : Fin 16), (5 : Fin 16)), ((13 : Fin 16), (7 : Fin 16)), ((13 : Fin 16), (10 : Fin 16)), ((14 : Fin 16), (0 : Fin 16)), ((14 : Fin 16), (1 : Fin 16)), ((14 : Fin 16), (2 : Fin 16)), ((14 : Fin 16), (3 : Fin 16)), ((14 : Fin 16), (4 : Fin 16)), ((14 : Fin 16), (7 : Fin 16)), ((14 : Fin 16), (8 : Fin 16)), ((14 : Fin 16), (9 : Fin 16)), ((15 : Fin 16), (0 : Fin 16)), ((15 : Fin 16), (1 : Fin 16)), ((15 : Fin 16), (2 : Fin 16)), ((15 : Fin 16), (4 : Fin 16)), ((15 : Fin 16), (8 : Fin 16)), ((15 : Fin 16), (9 : Fin 16))]

theorem base1_1874_unknowns : base1_1874.unknownList = base1_1874_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_1874_leaf : List (Row 16 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.floor {2} [0, 3]), 2), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.floor {5} [0, 6]), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 2), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 2),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 2), (.pos (.contact 0 4), 1),
    (.pos (.nosilent 0 7 1 3), 2), (.pos (.nosilent 0 8 1 4), 1), (.pos (.nosilent 0 9 2 4), 1),
    (.pos (.nosilent 0 10 2 5), 1), (.pos (.sees 0 3 [4, 8, 9, 12, 13]), 1), (.pos (.sees 0 4 [5, 10, 12, 14, 15]), 1),
    (.pos (.sees 0 5 [6, 11, 13, 14, 15]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_1874_leafM : List (List ℕ) :=
  [[], [9], [33], [65], [], [], [], [], [], [], [], [], [], [13072], [54304], [59456]]

/-- The masks are those of the entries. -/
theorem base1_1874_leafM_ok : base1_1874_leafM = base1_1874_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_1874_plainE : base1_1874.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_1874_inj : Function.Injective base1_1874.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_1874_ok : Leaf.okPart base1_1874 [] base1_1874_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_1874_chunk0 : Leaf.unkPartM base1_1874_leaf base1_1874_leafM (List.take 32 base1_1874_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_1874_chunk1 : Leaf.unkPartM base1_1874_leaf base1_1874_leafM (List.take 32 (List.drop 32 base1_1874_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_1874_chunk2 : Leaf.unkPartM base1_1874_leaf base1_1874_leafM (List.take 32 (List.drop 64 base1_1874_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_1874_chunk3 : Leaf.unkPartM base1_1874_leaf base1_1874_leafM (List.take 32 (List.drop 96 base1_1874_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_1874_chunk4 : Leaf.unkPartM base1_1874_leaf base1_1874_leafM (List.take 32 (List.drop 128 base1_1874_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 5. -/
theorem base1_1874_chunk5 : Leaf.unkPartM base1_1874_leaf base1_1874_leafM (List.take 32 (List.drop 160 base1_1874_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_1874_rest : Leaf.restPart base1_1874 base1_1874_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_1874_checked : Leaf.check base1_1874 [] base1_1874_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_1874) (ok := base1_1874_leaf) (chunks := [(List.take 32 base1_1874_U), (List.take 32 (List.drop 32 base1_1874_U)), (List.take 32 (List.drop 64 base1_1874_U)), (List.take 32 (List.drop 96 base1_1874_U)), (List.take 32 (List.drop 128 base1_1874_U)), (List.take 32 (List.drop 160 base1_1874_U))]) base1_1874_ok rfl ?_ base1_1874_leafM_ok ?_ base1_1874_rest
  · rw [base1_1874_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1874_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1874_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1874_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1874_chunk3
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1874_chunk4
    rcases List.mem_singleton.mp hc with rfl
    exact base1_1874_chunk5

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1875. A private group may be empty. -/
def base1_1875 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 3}, {1, 4}, {2, 5}, {3, 4}, {4, 5}, {3, 4, 5}],
   [8, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 2, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_1875_nz : NeZero base1_1875.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_1875_U : List (Fin base1_1875.n × Fin base1_1875.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((11 : Fin 15), (12 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (6 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (11 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (7 : Fin 15))]

theorem base1_1875_unknowns : base1_1875.unknownList = base1_1875_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_1875_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 4), 1), (.pos (.cap 6), 1),
    (.pos (.paircap 3 6), 2), (.pos (.paircap 8 10), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 3),
    (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 3), (.pos (.floor {0, 3} [0, 1, 4, 8]), 1), (.pos (.floor {1, 3} [0, 2, 4, 9]), 1),
    (.pos (.floor {2, 5} [0, 3, 6, 11]), 3), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 12, 13, 14]), 1), (.pos (.contact 0 1), 2),
    (.pos (.contact 0 2), 2), (.pos (.contact 0 4), 1), (.pos (.nosilent 0 7 1 3), 3),
    (.pos (.nosilent 0 8 1 4), 2), (.pos (.nosilent 0 9 2 4), 2), (.pos (.nosilent 0 10 2 5), 1),
    (.pos (.sees 0 4 [5, 10, 12, 13, 14]), 2), (.pos (.sees 4 2 [3, 7, 11]), 1), (.pos (.sees 6 0 [1, 7, 8]), 1),
    (.pos (.sees 6 1 [2, 9, 10]), 1), (.pos (.sees 10 3 [4, 8, 9, 12, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_1875_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [275], [533], [2121], [28785], [], [], [], [], [], [], [], [29728], [2184], [386], [1540], [21264]]

/-- The masks are those of the entries. -/
theorem base1_1875_leafM_ok : base1_1875_leafM = base1_1875_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_1875_plainE : base1_1875.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_1875_inj : Function.Injective base1_1875.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_1875_ok : Leaf.okPart base1_1875 [] base1_1875_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_1875_chunk0 : Leaf.unkPartM base1_1875_leaf base1_1875_leafM (List.take 32 base1_1875_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_1875_chunk1 : Leaf.unkPartM base1_1875_leaf base1_1875_leafM (List.take 32 (List.drop 32 base1_1875_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_1875_chunk2 : Leaf.unkPartM base1_1875_leaf base1_1875_leafM (List.take 32 (List.drop 64 base1_1875_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_1875_chunk3 : Leaf.unkPartM base1_1875_leaf base1_1875_leafM (List.take 32 (List.drop 96 base1_1875_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_1875_chunk4 : Leaf.unkPartM base1_1875_leaf base1_1875_leafM (List.take 32 (List.drop 128 base1_1875_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_1875_rest : Leaf.restPart base1_1875 base1_1875_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_1875_checked : Leaf.check base1_1875 [] base1_1875_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_1875) (ok := base1_1875_leaf) (chunks := [(List.take 32 base1_1875_U), (List.take 32 (List.drop 32 base1_1875_U)), (List.take 32 (List.drop 64 base1_1875_U)), (List.take 32 (List.drop 96 base1_1875_U)), (List.take 32 (List.drop 128 base1_1875_U))]) base1_1875_ok rfl ?_ base1_1875_leafM_ok ?_ base1_1875_rest
  · rw [base1_1875_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1875_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1875_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1875_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1875_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_1875_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1876. A private group may be empty. -/
def base1_1876 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 3}, {2, 3}, {4, 5}, {1, 4, 5}],
   [8, 4, 4, 3, 2, 2, 2, 1, 1, 1, 2, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_1876_nz : NeZero base1_1876.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_1876_U : List (Fin base1_1876.n × Fin base1_1876.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (12 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (10 : Fin 13))]

theorem base1_1876_unknowns : base1_1876.unknownList = base1_1876_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_1876_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.paircap 5 6), 2), (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 2), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 2),
    (.pos (.floor {4, 5} [0, 5, 6, 11]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.impossibleFloor {0, 2, 3} [0, 1, 3, 4, 7, 8, 10]), 2),
    (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9, 10]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 11, 12]), 1), (.pos (.impossibleFloor {0, 1, 2, 3} [0, 1, 2, 3, 4, 7, 8, 9, 10]), 2),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 3), 1),
    (.pos (.nosilent 0 8 1 4), 1), (.pos (.sees 0 3 [4, 8, 9, 10]), 1), (.pos (.sees 3 4 [5, 11, 12]), 1),
    (.pos (.sees 8 2 [3, 7, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_1876_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [2145], [143], [], [1565], [6245], [], [], [], [], [], [1808], [6176], [1160]]

/-- The masks are those of the entries. -/
theorem base1_1876_leafM_ok : base1_1876_leafM = base1_1876_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_1876_plainE : base1_1876.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_1876_inj : Function.Injective base1_1876.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_1876_ok : Leaf.okPart base1_1876 [] base1_1876_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_1876_chunk0 : Leaf.unkPartM base1_1876_leaf base1_1876_leafM (List.take 32 base1_1876_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_1876_chunk1 : Leaf.unkPartM base1_1876_leaf base1_1876_leafM (List.take 32 (List.drop 32 base1_1876_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_1876_chunk2 : Leaf.unkPartM base1_1876_leaf base1_1876_leafM (List.take 32 (List.drop 64 base1_1876_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_1876_chunk3 : Leaf.unkPartM base1_1876_leaf base1_1876_leafM (List.take 32 (List.drop 96 base1_1876_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_1876_rest : Leaf.restPart base1_1876 base1_1876_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_1876_checked : Leaf.check base1_1876 [] base1_1876_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_1876) (ok := base1_1876_leaf) (chunks := [(List.take 32 base1_1876_U), (List.take 32 (List.drop 32 base1_1876_U)), (List.take 32 (List.drop 64 base1_1876_U)), (List.take 32 (List.drop 96 base1_1876_U))]) base1_1876_ok rfl ?_ base1_1876_leafM_ok ?_ base1_1876_rest
  · rw [base1_1876_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1876_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1876_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1876_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_1876_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1877. A private group may be empty. -/
def base1_1877 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 3}, {2, 3}, {2, 4}, {3, 5}, {4, 5}, {1, 4, 5}],
   [8, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_1877_nz : NeZero base1_1877.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_1877_U : List (Fin base1_1877.n × Fin base1_1877.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (14 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (12 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (11 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (10 : Fin 15))]

theorem base1_1877_unknowns : base1_1877.unknownList = base1_1877_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_1877_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor (∅ : Finset (Fin 6)) [0]), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 6), 1), (.pos (.nosilent 0 7 1 3), 1),
    (.pos (.sees 0 3 [4, 8, 9, 10, 12]), 1), (.pos (.sees 0 4 [5, 11, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_1877_leafM : List (List ℕ) :=
  [[], [1], [9], [], [], [], [], [], [], [5904], [26656]]

/-- The masks are those of the entries. -/
theorem base1_1877_leafM_ok : base1_1877_leafM = base1_1877_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_1877_plainE : base1_1877.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_1877_inj : Function.Injective base1_1877.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_1877_ok : Leaf.okPart base1_1877 [] base1_1877_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_1877_chunk0 : Leaf.unkPartM base1_1877_leaf base1_1877_leafM (List.take 32 base1_1877_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_1877_chunk1 : Leaf.unkPartM base1_1877_leaf base1_1877_leafM (List.take 32 (List.drop 32 base1_1877_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_1877_chunk2 : Leaf.unkPartM base1_1877_leaf base1_1877_leafM (List.take 32 (List.drop 64 base1_1877_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_1877_chunk3 : Leaf.unkPartM base1_1877_leaf base1_1877_leafM (List.take 32 (List.drop 96 base1_1877_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_1877_chunk4 : Leaf.unkPartM base1_1877_leaf base1_1877_leafM (List.take 32 (List.drop 128 base1_1877_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_1877_rest : Leaf.restPart base1_1877 base1_1877_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_1877_checked : Leaf.check base1_1877 [] base1_1877_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_1877) (ok := base1_1877_leaf) (chunks := [(List.take 32 base1_1877_U), (List.take 32 (List.drop 32 base1_1877_U)), (List.take 32 (List.drop 64 base1_1877_U)), (List.take 32 (List.drop 96 base1_1877_U)), (List.take 32 (List.drop 128 base1_1877_U))]) base1_1877_ok rfl ?_ base1_1877_leafM_ok ?_ base1_1877_rest
  · rw [base1_1877_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1877_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1877_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1877_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1877_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_1877_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1878. A private group may be empty. -/
def base1_1878 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 3}, {2, 4}, {3, 5}, {4, 5}, {1, 4, 5}],
   [8, 4, 4, 3, 2, 2, 2, 1, 1, 1, 2, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_1878_nz : NeZero base1_1878.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_1878_U : List (Fin base1_1878.n × Fin base1_1878.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base1_1878_unknowns : base1_1878.unknownList = base1_1878_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_1878_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 3), 1), (.pos (.cap 4), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 2), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 2), (.pos (.floor {1, 3} [0, 2, 4, 9]), 1),
    (.pos (.floor {2, 4} [0, 3, 5, 10]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7, 8]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 3), 1),
    (.pos (.nosilent 0 8 1 4), 1), (.pos (.nosilent 0 9 2 4), 1), (.pos (.sees 0 4 [5, 10, 12, 13]), 1),
    (.pos (.sees 0 5 [6, 11, 12, 13]), 1), (.pos (.sees 3 1 [2, 9, 13]), 1), (.pos (.sees 4 4 [5, 10, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_1878_leafM : List (List ℕ) :=
  [[], [], [], [], [], [533], [1065], [411], [2137], [], [], [], [], [], [13344], [14400], [8708], [13344]]

/-- The masks are those of the entries. -/
theorem base1_1878_leafM_ok : base1_1878_leafM = base1_1878_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_1878_plainE : base1_1878.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_1878_inj : Function.Injective base1_1878.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_1878_ok : Leaf.okPart base1_1878 [] base1_1878_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_1878_chunk0 : Leaf.unkPartM base1_1878_leaf base1_1878_leafM (List.take 32 base1_1878_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_1878_chunk1 : Leaf.unkPartM base1_1878_leaf base1_1878_leafM (List.take 32 (List.drop 32 base1_1878_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_1878_chunk2 : Leaf.unkPartM base1_1878_leaf base1_1878_leafM (List.take 32 (List.drop 64 base1_1878_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_1878_chunk3 : Leaf.unkPartM base1_1878_leaf base1_1878_leafM (List.take 32 (List.drop 96 base1_1878_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_1878_chunk4 : Leaf.unkPartM base1_1878_leaf base1_1878_leafM (List.take 32 (List.drop 128 base1_1878_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_1878_rest : Leaf.restPart base1_1878 base1_1878_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_1878_checked : Leaf.check base1_1878 [] base1_1878_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_1878) (ok := base1_1878_leaf) (chunks := [(List.take 32 base1_1878_U), (List.take 32 (List.drop 32 base1_1878_U)), (List.take 32 (List.drop 64 base1_1878_U)), (List.take 32 (List.drop 96 base1_1878_U)), (List.take 32 (List.drop 128 base1_1878_U))]) base1_1878_ok rfl ?_ base1_1878_leafM_ok ?_ base1_1878_rest
  · rw [base1_1878_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1878_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1878_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1878_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1878_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_1878_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1879. A private group may be empty. -/
def base1_1879 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 3}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {1, 4, 5}],
   [8, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_1879_nz : NeZero base1_1879.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_1879_U : List (Fin base1_1879.n × Fin base1_1879.n) :=
  [((0 : Fin 16), (0 : Fin 16)), ((0 : Fin 16), (1 : Fin 16)), ((0 : Fin 16), (2 : Fin 16)), ((0 : Fin 16), (3 : Fin 16)), ((0 : Fin 16), (4 : Fin 16)), ((0 : Fin 16), (5 : Fin 16)), ((0 : Fin 16), (6 : Fin 16)), ((0 : Fin 16), (7 : Fin 16)), ((0 : Fin 16), (8 : Fin 16)), ((0 : Fin 16), (9 : Fin 16)), ((0 : Fin 16), (10 : Fin 16)), ((0 : Fin 16), (11 : Fin 16)), ((0 : Fin 16), (12 : Fin 16)), ((0 : Fin 16), (13 : Fin 16)), ((0 : Fin 16), (14 : Fin 16)), ((0 : Fin 16), (15 : Fin 16)), ((1 : Fin 16), (0 : Fin 16)), ((1 : Fin 16), (2 : Fin 16)), ((1 : Fin 16), (3 : Fin 16)), ((1 : Fin 16), (4 : Fin 16)), ((1 : Fin 16), (5 : Fin 16)), ((1 : Fin 16), (6 : Fin 16)), ((1 : Fin 16), (9 : Fin 16)), ((1 : Fin 16), (10 : Fin 16)), ((1 : Fin 16), (11 : Fin 16)), ((1 : Fin 16), (12 : Fin 16)), ((1 : Fin 16), (13 : Fin 16)), ((1 : Fin 16), (14 : Fin 16)), ((1 : Fin 16), (15 : Fin 16)), ((2 : Fin 16), (0 : Fin 16)), ((2 : Fin 16), (1 : Fin 16)), ((2 : Fin 16), (3 : Fin 16)), ((2 : Fin 16), (4 : Fin 16)), ((2 : Fin 16), (5 : Fin 16)), ((2 : Fin 16), (6 : Fin 16)), ((2 : Fin 16), (7 : Fin 16)), ((2 : Fin 16), (8 : Fin 16)), ((2 : Fin 16), (10 : Fin 16)), ((2 : Fin 16), (11 : Fin 16)), ((2 : Fin 16), (12 : Fin 16)), ((2 : Fin 16), (13 : Fin 16)), ((2 : Fin 16), (14 : Fin 16)), ((3 : Fin 16), (0 : Fin 16)), ((3 : Fin 16), (1 : Fin 16)), ((3 : Fin 16), (2 : Fin 16)), ((3 : Fin 16), (4 : Fin 16)), ((3 : Fin 16), (5 : Fin 16)), ((3 : Fin 16), (6 : Fin 16)), ((3 : Fin 16), (8 : Fin 16)), ((3 : Fin 16), (9 : Fin 16)), ((3 : Fin 16), (12 : Fin 16)), ((3 : Fin 16), (13 : Fin 16)), ((3 : Fin 16), (14 : Fin 16)), ((3 : Fin 16), (15 : Fin 16)), ((4 : Fin 16), (0 : Fin 16)), ((4 : Fin 16), (1 : Fin 16)), ((4 : Fin 16), (2 : Fin 16)), ((4 : Fin 16), (3 : Fin 16)), ((4 : Fin 16), (5 : Fin 16)), ((4 : Fin 16), (6 : Fin 16)), ((4 : Fin 16), (7 : Fin 16)), ((4 : Fin 16), (10 : Fin 16)), ((4 : Fin 16), (11 : Fin 16)), ((4 : Fin 16), (14 : Fin 16)), ((4 : Fin 16), (15 : Fin 16)), ((5 : Fin 16), (0 : Fin 16)), ((5 : Fin 16), (1 : Fin 16)), ((5 : Fin 16), (2 : Fin 16)), ((5 : Fin 16), (3 : Fin 16)), ((5 : Fin 16), (4 : Fin 16)), ((5 : Fin 16), (6 : Fin 16)), ((5 : Fin 16), (7 : Fin 16)), ((5 : Fin 16), (8 : Fin 16)), ((5 : Fin 16), (9 : Fin 16)), ((5 : Fin 16), (11 : Fin 16)), ((5 : Fin 16), (13 : Fin 16)), ((6 : Fin 16), (0 : Fin 16)), ((6 : Fin 16), (1 : Fin 16)), ((6 : Fin 16), (2 : Fin 16)), ((6 : Fin 16), (3 : Fin 16)), ((6 : Fin 16), (4 : Fin 16)), ((6 : Fin 16), (5 : Fin 16)), ((6 : Fin 16), (7 : Fin 16)), ((6 : Fin 16), (8 : Fin 16)), ((6 : Fin 16), (9 : Fin 16)), ((6 : Fin 16), (10 : Fin 16)), ((6 : Fin 16), (12 : Fin 16)), ((7 : Fin 16), (0 : Fin 16)), ((7 : Fin 16), (2 : Fin 16)), ((7 : Fin 16), (4 : Fin 16)), ((7 : Fin 16), (5 : Fin 16)), ((7 : Fin 16), (6 : Fin 16)), ((7 : Fin 16), (9 : Fin 16)), ((7 : Fin 16), (12 : Fin 16)), ((7 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (14 : Fin 16)), ((7 : Fin 16), (15 : Fin 16)), ((8 : Fin 16), (0 : Fin 16)), ((8 : Fin 16), (2 : Fin 16)), ((8 : Fin 16), (3 : Fin 16)), ((8 : Fin 16), (5 : Fin 16)), ((8 : Fin 16), (6 : Fin 16)), ((8 : Fin 16), (10 : Fin 16)), ((8 : Fin 16), (11 : Fin 16)), ((8 : Fin 16), (14 : Fin 16)), ((8 : Fin 16), (15 : Fin 16)), ((9 : Fin 16), (0 : Fin 16)), ((9 : Fin 16), (1 : Fin 16)), ((9 : Fin 16), (3 : Fin 16)), ((9 : Fin 16), (5 : Fin 16)), ((9 : Fin 16), (6 : Fin 16)), ((9 : Fin 16), (7 : Fin 16)), ((9 : Fin 16), (10 : Fin 16)), ((9 : Fin 16), (11 : Fin 16)), ((9 : Fin 16), (14 : Fin 16)), ((10 : Fin 16), (0 : Fin 16)), ((10 : Fin 16), (1 : Fin 16)), ((10 : Fin 16), (2 : Fin 16)), ((10 : Fin 16), (4 : Fin 16)), ((10 : Fin 16), (6 : Fin 16)), ((10 : Fin 16), (8 : Fin 16)), ((10 : Fin 16), (9 : Fin 16)), ((10 : Fin 16), (13 : Fin 16)), ((11 : Fin 16), (0 : Fin 16)), ((11 : Fin 16), (1 : Fin 16)), ((11 : Fin 16), (2 : Fin 16)), ((11 : Fin 16), (4 : Fin 16)), ((11 : Fin 16), (5 : Fin 16)), ((11 : Fin 16), (8 : Fin 16)), ((11 : Fin 16), (9 : Fin 16)), ((11 : Fin 16), (12 : Fin 16)), ((12 : Fin 16), (0 : Fin 16)), ((12 : Fin 16), (1 : Fin 16)), ((12 : Fin 16), (2 : Fin 16)), ((12 : Fin 16), (3 : Fin 16)), ((12 : Fin 16), (6 : Fin 16)), ((12 : Fin 16), (7 : Fin 16)), ((12 : Fin 16), (11 : Fin 16)), ((13 : Fin 16), (0 : Fin 16)), ((13 : Fin 16), (1 : Fin 16)), ((13 : Fin 16), (2 : Fin 16)), ((13 : Fin 16), (3 : Fin 16)), ((13 : Fin 16), (5 : Fin 16)), ((13 : Fin 16), (7 : Fin 16)), ((13 : Fin 16), (10 : Fin 16)), ((14 : Fin 16), (0 : Fin 16)), ((14 : Fin 16), (1 : Fin 16)), ((14 : Fin 16), (2 : Fin 16)), ((14 : Fin 16), (3 : Fin 16)), ((14 : Fin 16), (4 : Fin 16)), ((14 : Fin 16), (7 : Fin 16)), ((14 : Fin 16), (8 : Fin 16)), ((14 : Fin 16), (9 : Fin 16)), ((15 : Fin 16), (0 : Fin 16)), ((15 : Fin 16), (1 : Fin 16)), ((15 : Fin 16), (3 : Fin 16)), ((15 : Fin 16), (4 : Fin 16)), ((15 : Fin 16), (7 : Fin 16)), ((15 : Fin 16), (8 : Fin 16))]

theorem base1_1879_unknowns : base1_1879.unknownList = base1_1879_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_1879_leaf : List (Row 16 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 3), 1), (.pos (.cap 4), 1),
    (.pos (.floor {2} [0, 3]), 1), (.pos (.floor {4} [0, 5]), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 3),
    (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 3), (.pos (.floor {1, 3} [0, 2, 4, 9]), 1), (.pos (.floor {2, 5} [0, 3, 6, 11]), 1),
    (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7, 8]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10, 12]), 1), (.pos (.contact 0 1), 2),
    (.pos (.contact 0 2), 2), (.pos (.nosilent 0 7 1 3), 2), (.pos (.nosilent 0 8 1 4), 1),
    (.pos (.nosilent 0 9 2 4), 1), (.pos (.sees 0 3 [4, 8, 9, 12, 13]), 1), (.pos (.sees 0 4 [5, 10, 12, 14, 15]), 1),
    (.pos (.sees 0 5 [6, 11, 13, 14, 15]), 2), (.pos (.sees 3 1 [2, 9, 15]), 1), (.pos (.sees 4 5 [6, 11, 13, 14, 15]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_1879_leafM : List (List ℕ) :=
  [[], [], [], [9], [33], [], [], [533], [2121], [411], [5177], [], [], [], [], [], [13072], [54304], [59456], [33284], [59456]]

/-- The masks are those of the entries. -/
theorem base1_1879_leafM_ok : base1_1879_leafM = base1_1879_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base1_1879_plainE : base1_1879.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_1879_inj : Function.Injective base1_1879.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_1879_ok : Leaf.okPart base1_1879 [] base1_1879_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_1879_chunk0 : Leaf.unkPartM base1_1879_leaf base1_1879_leafM (List.take 32 base1_1879_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_1879_chunk1 : Leaf.unkPartM base1_1879_leaf base1_1879_leafM (List.take 32 (List.drop 32 base1_1879_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_1879_chunk2 : Leaf.unkPartM base1_1879_leaf base1_1879_leafM (List.take 32 (List.drop 64 base1_1879_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_1879_chunk3 : Leaf.unkPartM base1_1879_leaf base1_1879_leafM (List.take 32 (List.drop 96 base1_1879_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_1879_chunk4 : Leaf.unkPartM base1_1879_leaf base1_1879_leafM (List.take 32 (List.drop 128 base1_1879_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_1879_rest : Leaf.restPart base1_1879 base1_1879_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_1879_checked : Leaf.check base1_1879 [] base1_1879_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_1879) (ok := base1_1879_leaf) (chunks := [(List.take 32 base1_1879_U), (List.take 32 (List.drop 32 base1_1879_U)), (List.take 32 (List.drop 64 base1_1879_U)), (List.take 32 (List.drop 96 base1_1879_U)), (List.take 32 (List.drop 128 base1_1879_U))]) base1_1879_ok rfl ?_ base1_1879_leafM_ok ?_ base1_1879_rest
  · rw [base1_1879_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1879_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1879_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1879_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1879_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_1879_chunk4

end Erdos151
