import MathProofs.Erdos151.RamseyClassFast

/-! Representatives 1340 to 1359 of the count triple (8, 17, 36) at 131 edges.
Every representative is a configuration with one leaf whose certificate the kernel
checks in parts: the entries, the unknowns in chunks (by the values of their positions and
the bit masks of their lists), and the remaining conditions. The unknowns are listed once;
the chunks are cuts of that list. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1340. A private group that is empty is not listed. -/
def base1_1340 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 2}, {1, 3}, {3, 5}, {4, 5}, {3, 4, 5}],
   [8, 4, 4, 3, 3, 2, 1, 2, 1, 1, 1, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_1340_nz : NeZero base1_1340.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_1340_U : List (Fin base1_1340.n × Fin base1_1340.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (8 : Fin 13))]

theorem base1_1340_unknowns : base1_1340.unknownList = base1_1340_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_1340_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 3), 1), (.pos (.cap 4), 1),
    (.pos (.paircap 5 6), 1), (.pos (.paircap 5 10), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 2), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 2), (.pos (.impossibleFloor {1, 2} [0, 2, 3, 8]), 2),
    (.pos (.impossibleFloor {1, 3} [0, 2, 4, 9]), 2), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 2), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7]), 1),
    (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 9]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 10, 11, 12]), 1), (.pos (.impossibleFloor {0, 1, 2, 3} [0, 1, 2, 3, 4, 7, 8, 9]), 2),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 5), 1),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.nosilent 0 8 2 3), 1), (.pos (.nosilent 0 9 2 4), 1),
    (.pos (.sees 0 5 [6, 10, 11, 12]), 1), (.pos (.sees 3 4 [5, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_1340_leafM : List (List ℕ) :=
  [[], [], [], [], [], [9], [], [], [], [], [], [155], [797], [7281], [], [], [], [], [], [], [], [7232], [6176]]

/-- The masks are those of the entries. -/
theorem base1_1340_leafM_ok : base1_1340_leafM = base1_1340_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_1340_plainE : base1_1340.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_1340_inj : Function.Injective base1_1340.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_1340_ok : Leaf.okPart base1_1340 [] base1_1340_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_1340_chunk0 : Leaf.unkPartM base1_1340_leaf base1_1340_leafM (List.take 32 base1_1340_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_1340_chunk1 : Leaf.unkPartM base1_1340_leaf base1_1340_leafM (List.take 32 (List.drop 32 base1_1340_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_1340_chunk2 : Leaf.unkPartM base1_1340_leaf base1_1340_leafM (List.take 32 (List.drop 64 base1_1340_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_1340_chunk3 : Leaf.unkPartM base1_1340_leaf base1_1340_leafM (List.take 32 (List.drop 96 base1_1340_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_1340_rest : Leaf.restPart base1_1340 base1_1340_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_1340_checked : Leaf.check base1_1340 [] base1_1340_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_1340) (ok := base1_1340_leaf) (chunks := [(List.take 32 base1_1340_U), (List.take 32 (List.drop 32 base1_1340_U)), (List.take 32 (List.drop 64 base1_1340_U)), (List.take 32 (List.drop 96 base1_1340_U))]) base1_1340_ok rfl ?_ base1_1340_leafM_ok ?_ base1_1340_rest
  · rw [base1_1340_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1340_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1340_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1340_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_1340_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1341. A private group that is empty is not listed. -/
def base1_1341 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 2}, {3, 5}, {4, 5}, {1, 3, 4}],
   [8, 4, 4, 3, 3, 2, 1, 2, 1, 2, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_1341_nz : NeZero base1_1341.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_1341_U : List (Fin base1_1341.n × Fin base1_1341.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((1 : Fin 12), (11 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (7 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (9 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (11 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (8 : Fin 12)), ((4 : Fin 12), (10 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (9 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (8 : Fin 12)), ((6 : Fin 12), (11 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (2 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (10 : Fin 12)), ((7 : Fin 12), (11 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (4 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (6 : Fin 12)), ((8 : Fin 12), (9 : Fin 12)), ((8 : Fin 12), (10 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (3 : Fin 12)), ((9 : Fin 12), (5 : Fin 12)), ((9 : Fin 12), (7 : Fin 12)), ((9 : Fin 12), (8 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (4 : Fin 12)), ((10 : Fin 12), (7 : Fin 12)), ((10 : Fin 12), (8 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (1 : Fin 12)), ((11 : Fin 12), (3 : Fin 12)), ((11 : Fin 12), (6 : Fin 12)), ((11 : Fin 12), (7 : Fin 12))]

theorem base1_1341_unknowns : base1_1341.unknownList = base1_1341_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_1341_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 6), 1), (.pos (.floor {2} [0, 3]), 2),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 2), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 2), (.pos (.impossibleFloor {1, 2} [0, 2, 3, 8]), 2),
    (.pos (.floor {3, 5} [0, 4, 6, 9]), 1), (.pos (.floor {4, 5} [0, 5, 6, 10]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 2),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 2), (.pos (.contact 0 4), 1),
    (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 3), 2), (.pos (.nosilent 0 8 2 3), 2),
    (.pos (.pair 2 6 (none : Option (Fin 12))), 1), (.pos (.sees 0 5 [6, 9, 10]), 1), (.pos (.sees 6 2 [3, 7, 8]), 1),
    (.pos (.sees 11 5 [6, 9, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_1341_leafM : List (List ℕ) :=
  [[], [], [9], [], [], [], [593], [1121], [], [], [], [], [], [], [], [], [1600], [392], [1600]]

/-- The masks are those of the entries. -/
theorem base1_1341_leafM_ok : base1_1341_leafM = base1_1341_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_1341_plainE : base1_1341.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_1341_inj : Function.Injective base1_1341.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_1341_ok : Leaf.okPart base1_1341 [] base1_1341_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_1341_chunk0 : Leaf.unkPartM base1_1341_leaf base1_1341_leafM (List.take 32 base1_1341_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_1341_chunk1 : Leaf.unkPartM base1_1341_leaf base1_1341_leafM (List.take 32 (List.drop 32 base1_1341_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_1341_chunk2 : Leaf.unkPartM base1_1341_leaf base1_1341_leafM (List.take 32 (List.drop 64 base1_1341_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_1341_chunk3 : Leaf.unkPartM base1_1341_leaf base1_1341_leafM (List.take 32 (List.drop 96 base1_1341_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_1341_rest : Leaf.restPart base1_1341 base1_1341_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_1341_checked : Leaf.check base1_1341 [] base1_1341_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_1341) (ok := base1_1341_leaf) (chunks := [(List.take 32 base1_1341_U), (List.take 32 (List.drop 32 base1_1341_U)), (List.take 32 (List.drop 64 base1_1341_U)), (List.take 32 (List.drop 96 base1_1341_U))]) base1_1341_ok rfl ?_ base1_1341_leafM_ok ?_ base1_1341_rest
  · rw [base1_1341_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1341_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1341_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1341_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_1341_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1342. A private group that is empty is not listed. -/
def base1_1342 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 2}, {3, 4}, {3, 5}, {4, 5}, {1, 3, 5}],
   [8, 4, 4, 3, 3, 2, 1, 2, 1, 1, 1, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_1342_nz : NeZero base1_1342.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_1342_U : List (Fin base1_1342.n × Fin base1_1342.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (7 : Fin 13))]

theorem base1_1342_unknowns : base1_1342.unknownList = base1_1342_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_1342_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 5 6), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 1), (.pos (.impossibleFloor {1, 2} [0, 2, 3, 8]), 1),
    (.pos (.floor {4, 5} [0, 5, 6, 11]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 3), 1), (.pos (.nosilent 0 8 2 3), 1),
    (.pos (.sees 0 3 [4, 9, 10, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_1342_leafM : List (List ℕ) :=
  [[], [], [9], [], [], [], [2145], [], [], [], [], [], [5648]]

/-- The masks are those of the entries. -/
theorem base1_1342_leafM_ok : base1_1342_leafM = base1_1342_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_1342_plainE : base1_1342.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_1342_inj : Function.Injective base1_1342.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_1342_ok : Leaf.okPart base1_1342 [] base1_1342_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_1342_chunk0 : Leaf.unkPartM base1_1342_leaf base1_1342_leafM (List.take 32 base1_1342_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_1342_chunk1 : Leaf.unkPartM base1_1342_leaf base1_1342_leafM (List.take 32 (List.drop 32 base1_1342_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_1342_chunk2 : Leaf.unkPartM base1_1342_leaf base1_1342_leafM (List.take 32 (List.drop 64 base1_1342_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_1342_chunk3 : Leaf.unkPartM base1_1342_leaf base1_1342_leafM (List.take 32 (List.drop 96 base1_1342_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_1342_rest : Leaf.restPart base1_1342 base1_1342_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_1342_checked : Leaf.check base1_1342 [] base1_1342_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_1342) (ok := base1_1342_leaf) (chunks := [(List.take 32 base1_1342_U), (List.take 32 (List.drop 32 base1_1342_U)), (List.take 32 (List.drop 64 base1_1342_U)), (List.take 32 (List.drop 96 base1_1342_U))]) base1_1342_ok rfl ?_ base1_1342_leafM_ok ?_ base1_1342_rest
  · rw [base1_1342_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1342_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1342_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1342_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_1342_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1343. A private group that is empty is not listed. -/
def base1_1343 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 2}, {1, 4}, {3, 5}, {4, 5}, {3, 4, 5}],
   [8, 4, 4, 3, 3, 2, 1, 2, 1, 1, 2, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_1343_nz : NeZero base1_1343.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_1343_U : List (Fin base1_1343.n × Fin base1_1343.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (8 : Fin 13))]

theorem base1_1343_unknowns : base1_1343.unknownList = base1_1343_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_1343_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {2} [0, 3]), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 1), (.pos (.impossibleFloor {1, 2} [0, 2, 3, 8]), 1),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 3), 1), (.pos (.nosilent 0 8 2 3), 1),
    (.pos (.nosilent 0 9 2 5), 1), (.pos (.sees 0 5 [6, 10, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_1343_leafM : List (List ℕ) :=
  [[], [9], [17], [], [], [], [], [], [], [], [], [], [], [7232]]

/-- The masks are those of the entries. -/
theorem base1_1343_leafM_ok : base1_1343_leafM = base1_1343_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_1343_plainE : base1_1343.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_1343_inj : Function.Injective base1_1343.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_1343_ok : Leaf.okPart base1_1343 [] base1_1343_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_1343_chunk0 : Leaf.unkPartM base1_1343_leaf base1_1343_leafM (List.take 32 base1_1343_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_1343_chunk1 : Leaf.unkPartM base1_1343_leaf base1_1343_leafM (List.take 32 (List.drop 32 base1_1343_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_1343_chunk2 : Leaf.unkPartM base1_1343_leaf base1_1343_leafM (List.take 32 (List.drop 64 base1_1343_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_1343_chunk3 : Leaf.unkPartM base1_1343_leaf base1_1343_leafM (List.take 32 (List.drop 96 base1_1343_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_1343_rest : Leaf.restPart base1_1343 base1_1343_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_1343_checked : Leaf.check base1_1343 [] base1_1343_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_1343) (ok := base1_1343_leaf) (chunks := [(List.take 32 base1_1343_U), (List.take 32 (List.drop 32 base1_1343_U)), (List.take 32 (List.drop 64 base1_1343_U)), (List.take 32 (List.drop 96 base1_1343_U))]) base1_1343_ok rfl ?_ base1_1343_leafM_ok ?_ base1_1343_rest
  · rw [base1_1343_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1343_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1343_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1343_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_1343_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1344. A private group that is empty is not listed. -/
def base1_1344 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 2}, {3, 4}, {3, 5}, {4, 5}, {1, 4, 5}],
   [8, 4, 4, 3, 3, 2, 1, 2, 1, 1, 2, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_1344_nz : NeZero base1_1344.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_1344_U : List (Fin base1_1344.n × Fin base1_1344.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (7 : Fin 13))]

theorem base1_1344_unknowns : base1_1344.unknownList = base1_1344_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_1344_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 3), 1), (.pos (.cap 4), 1),
    (.pos (.floor {2} [0, 3]), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 3), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 3),
    (.pos (.impossibleFloor {1, 2} [0, 2, 3, 8]), 3), (.pos (.floor {2, 4} [0, 3, 5]), 1), (.pos (.floor {3, 4} [0, 4, 5, 9]), 1),
    (.pos (.floor {3, 5} [0, 4, 6, 10]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 3), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7]), 1),
    (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8]), 1), (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 2),
    (.pos (.nosilent 0 7 1 3), 2), (.pos (.nosilent 0 8 2 3), 2), (.pos (.sees 0 4 [5, 9, 11, 12]), 1),
    (.pos (.sees 0 5 [6, 10, 11, 12]), 2), (.pos (.sees 3 5 [6, 10, 11, 12]), 1), (.pos (.sees 11 3 [4, 9, 10]), 1),
    (.pos (.sees 12 3 [4, 9, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_1344_leafM : List (List ℕ) :=
  [[], [], [], [9], [], [], [], [41], [561], [1105], [], [155], [285], [], [], [], [], [6688], [7232], [7232], [1552], [1552]]

/-- The masks are those of the entries. -/
theorem base1_1344_leafM_ok : base1_1344_leafM = base1_1344_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_1344_plainE : base1_1344.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_1344_inj : Function.Injective base1_1344.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_1344_ok : Leaf.okPart base1_1344 [] base1_1344_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_1344_chunk0 : Leaf.unkPartM base1_1344_leaf base1_1344_leafM (List.take 32 base1_1344_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_1344_chunk1 : Leaf.unkPartM base1_1344_leaf base1_1344_leafM (List.take 32 (List.drop 32 base1_1344_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_1344_chunk2 : Leaf.unkPartM base1_1344_leaf base1_1344_leafM (List.take 32 (List.drop 64 base1_1344_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_1344_chunk3 : Leaf.unkPartM base1_1344_leaf base1_1344_leafM (List.take 32 (List.drop 96 base1_1344_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_1344_rest : Leaf.restPart base1_1344 base1_1344_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_1344_checked : Leaf.check base1_1344 [] base1_1344_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_1344) (ok := base1_1344_leaf) (chunks := [(List.take 32 base1_1344_U), (List.take 32 (List.drop 32 base1_1344_U)), (List.take 32 (List.drop 64 base1_1344_U)), (List.take 32 (List.drop 96 base1_1344_U))]) base1_1344_ok rfl ?_ base1_1344_leafM_ok ?_ base1_1344_rest
  · rw [base1_1344_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1344_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1344_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1344_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_1344_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1345. A private group that is empty is not listed. -/
def base1_1345 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 2}, {1, 5}, {3, 4}, {3, 5}, {4, 5}, {3, 4, 5}],
   [8, 4, 4, 3, 3, 2, 1, 2, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_1345_nz : NeZero base1_1345.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_1345_U : List (Fin base1_1345.n × Fin base1_1345.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base1_1345_unknowns : base1_1345.unknownList = base1_1345_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_1345_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {2} [0, 3]), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 1), (.pos (.impossibleFloor {1, 2} [0, 2, 3, 8]), 1),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 3), 1), (.pos (.nosilent 0 8 2 3), 1),
    (.pos (.sees 0 5 [6, 9, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_1345_leafM : List (List ℕ) :=
  [[], [9], [17], [], [], [], [], [], [], [], [], [], [14912]]

/-- The masks are those of the entries. -/
theorem base1_1345_leafM_ok : base1_1345_leafM = base1_1345_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_1345_plainE : base1_1345.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_1345_inj : Function.Injective base1_1345.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_1345_ok : Leaf.okPart base1_1345 [] base1_1345_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_1345_chunk0 : Leaf.unkPartM base1_1345_leaf base1_1345_leafM (List.take 32 base1_1345_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_1345_chunk1 : Leaf.unkPartM base1_1345_leaf base1_1345_leafM (List.take 32 (List.drop 32 base1_1345_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_1345_chunk2 : Leaf.unkPartM base1_1345_leaf base1_1345_leafM (List.take 32 (List.drop 64 base1_1345_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_1345_chunk3 : Leaf.unkPartM base1_1345_leaf base1_1345_leafM (List.take 32 (List.drop 96 base1_1345_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_1345_chunk4 : Leaf.unkPartM base1_1345_leaf base1_1345_leafM (List.take 32 (List.drop 128 base1_1345_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_1345_rest : Leaf.restPart base1_1345 base1_1345_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_1345_checked : Leaf.check base1_1345 [] base1_1345_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_1345) (ok := base1_1345_leaf) (chunks := [(List.take 32 base1_1345_U), (List.take 32 (List.drop 32 base1_1345_U)), (List.take 32 (List.drop 64 base1_1345_U)), (List.take 32 (List.drop 96 base1_1345_U)), (List.take 32 (List.drop 128 base1_1345_U))]) base1_1345_ok rfl ?_ base1_1345_leafM_ok ?_ base1_1345_rest
  · rw [base1_1345_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1345_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1345_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1345_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1345_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_1345_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1346. A private group that is empty is not listed. -/
def base1_1346 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {3, 5}, {4, 5}, {1, 2, 3}],
   [8, 4, 4, 3, 3, 2, 1, 2, 1, 1, 4, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_1346_nz : NeZero base1_1346.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_1346_U : List (Fin base1_1346.n × Fin base1_1346.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((1 : Fin 12), (11 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (7 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (8 : Fin 12)), ((3 : Fin 12), (9 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (10 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (9 : Fin 12)), ((5 : Fin 12), (11 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (8 : Fin 12)), ((6 : Fin 12), (11 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (2 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (10 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (3 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (6 : Fin 12)), ((8 : Fin 12), (7 : Fin 12)), ((8 : Fin 12), (10 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (3 : Fin 12)), ((9 : Fin 12), (5 : Fin 12)), ((9 : Fin 12), (7 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (4 : Fin 12)), ((10 : Fin 12), (7 : Fin 12)), ((10 : Fin 12), (8 : Fin 12)), ((10 : Fin 12), (11 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (1 : Fin 12)), ((11 : Fin 12), (5 : Fin 12)), ((11 : Fin 12), (6 : Fin 12)), ((11 : Fin 12), (10 : Fin 12))]

theorem base1_1346_unknowns : base1_1346.unknownList = base1_1346_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_1346_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 3), 1), (.pos (.cap 4), 1),
    (.pos (.paircap 5 6), 2), (.pos (.paircap 5 9), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 2),
    (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 2), (.pos (.impossibleFloor {1, 3} [0, 2, 4, 8]), 2), (.pos (.floor {4, 5} [0, 5, 6, 10]), 1),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 2), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 11]), 1),
    (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 9, 10]), 1), (.pos (.impossibleFloor {0, 1, 2, 3} [0, 1, 2, 3, 4, 7, 8, 11]), 2), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.nosilent 0 8 2 4), 1), (.pos (.pair 3 5 (none : Option (Fin 12))), 1),
    (.pos (.sees 0 2 [3, 7, 11]), 1), (.pos (.sees 3 5 [6, 9, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_1346_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [1121], [], [155], [2333], [1649], [], [], [], [], [], [2184], [1600]]

/-- The masks are those of the entries. -/
theorem base1_1346_leafM_ok : base1_1346_leafM = base1_1346_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_1346_plainE : base1_1346.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_1346_inj : Function.Injective base1_1346.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_1346_ok : Leaf.okPart base1_1346 [] base1_1346_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_1346_chunk0 : Leaf.unkPartM base1_1346_leaf base1_1346_leafM (List.take 32 base1_1346_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_1346_chunk1 : Leaf.unkPartM base1_1346_leaf base1_1346_leafM (List.take 32 (List.drop 32 base1_1346_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_1346_chunk2 : Leaf.unkPartM base1_1346_leaf base1_1346_leafM (List.take 32 (List.drop 64 base1_1346_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_1346_chunk3 : Leaf.unkPartM base1_1346_leaf base1_1346_leafM (List.take 32 (List.drop 96 base1_1346_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_1346_rest : Leaf.restPart base1_1346 base1_1346_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_1346_checked : Leaf.check base1_1346 [] base1_1346_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_1346) (ok := base1_1346_leaf) (chunks := [(List.take 32 base1_1346_U), (List.take 32 (List.drop 32 base1_1346_U)), (List.take 32 (List.drop 64 base1_1346_U)), (List.take 32 (List.drop 96 base1_1346_U))]) base1_1346_ok rfl ?_ base1_1346_leafM_ok ?_ base1_1346_rest
  · rw [base1_1346_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1346_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1346_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1346_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_1346_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1347. A private group that is empty is not listed. -/
def base1_1347 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 4}, {3, 5}, {4, 5}, {1, 2, 3}],
   [8, 4, 4, 3, 3, 2, 1, 2, 1, 2, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_1347_nz : NeZero base1_1347.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_1347_U : List (Fin base1_1347.n × Fin base1_1347.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((1 : Fin 12), (11 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (7 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (8 : Fin 12)), ((3 : Fin 12), (9 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (8 : Fin 12)), ((4 : Fin 12), (10 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (9 : Fin 12)), ((5 : Fin 12), (11 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (8 : Fin 12)), ((6 : Fin 12), (11 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (2 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (10 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (3 : Fin 12)), ((8 : Fin 12), (4 : Fin 12)), ((8 : Fin 12), (6 : Fin 12)), ((8 : Fin 12), (7 : Fin 12)), ((8 : Fin 12), (9 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (3 : Fin 12)), ((9 : Fin 12), (5 : Fin 12)), ((9 : Fin 12), (7 : Fin 12)), ((9 : Fin 12), (8 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (4 : Fin 12)), ((10 : Fin 12), (7 : Fin 12)), ((10 : Fin 12), (11 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (1 : Fin 12)), ((11 : Fin 12), (5 : Fin 12)), ((11 : Fin 12), (6 : Fin 12)), ((11 : Fin 12), (10 : Fin 12))]

theorem base1_1347_unknowns : base1_1347.unknownList = base1_1347_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_1347_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {2} [0, 3]), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 5), 1),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.nosilent 0 8 2 5), 1), (.pos (.sees 0 5 [6, 9, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_1347_leafM : List (List ℕ) :=
  [[], [9], [17], [], [], [], [], [], [], [], [], [1600]]

/-- The masks are those of the entries. -/
theorem base1_1347_leafM_ok : base1_1347_leafM = base1_1347_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_1347_plainE : base1_1347.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_1347_inj : Function.Injective base1_1347.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_1347_ok : Leaf.okPart base1_1347 [] base1_1347_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_1347_chunk0 : Leaf.unkPartM base1_1347_leaf base1_1347_leafM (List.take 32 base1_1347_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_1347_chunk1 : Leaf.unkPartM base1_1347_leaf base1_1347_leafM (List.take 32 (List.drop 32 base1_1347_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_1347_chunk2 : Leaf.unkPartM base1_1347_leaf base1_1347_leafM (List.take 32 (List.drop 64 base1_1347_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_1347_chunk3 : Leaf.unkPartM base1_1347_leaf base1_1347_leafM (List.take 32 (List.drop 96 base1_1347_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_1347_rest : Leaf.restPart base1_1347 base1_1347_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_1347_checked : Leaf.check base1_1347 [] base1_1347_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_1347) (ok := base1_1347_leaf) (chunks := [(List.take 32 base1_1347_U), (List.take 32 (List.drop 32 base1_1347_U)), (List.take 32 (List.drop 64 base1_1347_U)), (List.take 32 (List.drop 96 base1_1347_U))]) base1_1347_ok rfl ?_ base1_1347_leafM_ok ?_ base1_1347_rest
  · rw [base1_1347_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1347_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1347_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1347_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_1347_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1348. A private group that is empty is not listed. -/
def base1_1348 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 5}, {3, 4}, {3, 5}, {4, 5}, {1, 2, 3}],
   [8, 4, 4, 3, 3, 2, 1, 2, 1, 1, 1, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_1348_nz : NeZero base1_1348.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_1348_U : List (Fin base1_1348.n × Fin base1_1348.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (12 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (6 : Fin 13)), ((12 : Fin 13), (11 : Fin 13))]

theorem base1_1348_unknowns : base1_1348.unknownList = base1_1348_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_1348_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 5 6), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 1), (.pos (.floor {4, 5} [0, 5, 6, 11]), 1),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.sees 0 3 [4, 9, 10, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_1348_leafM : List (List ℕ) :=
  [[], [], [9], [], [], [2145], [], [], [], [], [5648]]

/-- The masks are those of the entries. -/
theorem base1_1348_leafM_ok : base1_1348_leafM = base1_1348_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_1348_plainE : base1_1348.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_1348_inj : Function.Injective base1_1348.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_1348_ok : Leaf.okPart base1_1348 [] base1_1348_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_1348_chunk0 : Leaf.unkPartM base1_1348_leaf base1_1348_leafM (List.take 32 base1_1348_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_1348_chunk1 : Leaf.unkPartM base1_1348_leaf base1_1348_leafM (List.take 32 (List.drop 32 base1_1348_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_1348_chunk2 : Leaf.unkPartM base1_1348_leaf base1_1348_leafM (List.take 32 (List.drop 64 base1_1348_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_1348_chunk3 : Leaf.unkPartM base1_1348_leaf base1_1348_leafM (List.take 32 (List.drop 96 base1_1348_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_1348_rest : Leaf.restPart base1_1348 base1_1348_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_1348_checked : Leaf.check base1_1348 [] base1_1348_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_1348) (ok := base1_1348_leaf) (chunks := [(List.take 32 base1_1348_U), (List.take 32 (List.drop 32 base1_1348_U)), (List.take 32 (List.drop 64 base1_1348_U)), (List.take 32 (List.drop 96 base1_1348_U))]) base1_1348_ok rfl ?_ base1_1348_leafM_ok ?_ base1_1348_rest
  · rw [base1_1348_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1348_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1348_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1348_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_1348_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1349. A private group that is empty is not listed. -/
def base1_1349 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {3, 5}, {4, 5}, {1, 2, 4}],
   [8, 4, 4, 3, 3, 2, 1, 2, 1, 2, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_1349_nz : NeZero base1_1349.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_1349_U : List (Fin base1_1349.n × Fin base1_1349.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((1 : Fin 12), (11 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (7 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (8 : Fin 12)), ((3 : Fin 12), (9 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (10 : Fin 12)), ((4 : Fin 12), (11 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (9 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (8 : Fin 12)), ((6 : Fin 12), (11 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (2 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (10 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (3 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (6 : Fin 12)), ((8 : Fin 12), (7 : Fin 12)), ((8 : Fin 12), (10 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (3 : Fin 12)), ((9 : Fin 12), (5 : Fin 12)), ((9 : Fin 12), (7 : Fin 12)), ((9 : Fin 12), (11 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (4 : Fin 12)), ((10 : Fin 12), (7 : Fin 12)), ((10 : Fin 12), (8 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (1 : Fin 12)), ((11 : Fin 12), (4 : Fin 12)), ((11 : Fin 12), (6 : Fin 12)), ((11 : Fin 12), (9 : Fin 12))]

theorem base1_1349_unknowns : base1_1349.unknownList = base1_1349_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_1349_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 4), 1),
    (.pos (.paircap 5 6), 1), (.pos (.paircap 5 9), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 2), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 2), (.pos (.impossibleFloor {1, 3} [0, 2, 4, 8]), 2),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 2), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 8]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7]), 1),
    (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 9, 10]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 3), 1), (.pos (.pair 1 5 (none : Option (Fin 12))), 1),
    (.pos (.nosilent 0 8 2 4), 1), (.pos (.sees 0 5 [6, 9, 10]), 1), (.pos (.sees 1 5 [6, 9, 10]), 1),
    (.pos (.sees 11 0 [1, 7]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_1349_leafM : List (List ℕ) :=
  [[], [], [], [], [], [9], [], [], [], [], [279], [155], [1649], [], [], [], [], [], [], [1600], [1600], [130]]

/-- The masks are those of the entries. -/
theorem base1_1349_leafM_ok : base1_1349_leafM = base1_1349_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_1349_plainE : base1_1349.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_1349_inj : Function.Injective base1_1349.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_1349_ok : Leaf.okPart base1_1349 [] base1_1349_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_1349_chunk0 : Leaf.unkPartM base1_1349_leaf base1_1349_leafM (List.take 32 base1_1349_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_1349_chunk1 : Leaf.unkPartM base1_1349_leaf base1_1349_leafM (List.take 32 (List.drop 32 base1_1349_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_1349_chunk2 : Leaf.unkPartM base1_1349_leaf base1_1349_leafM (List.take 32 (List.drop 64 base1_1349_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_1349_chunk3 : Leaf.unkPartM base1_1349_leaf base1_1349_leafM (List.take 32 (List.drop 96 base1_1349_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_1349_rest : Leaf.restPart base1_1349 base1_1349_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_1349_checked : Leaf.check base1_1349 [] base1_1349_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_1349) (ok := base1_1349_leaf) (chunks := [(List.take 32 base1_1349_U), (List.take 32 (List.drop 32 base1_1349_U)), (List.take 32 (List.drop 64 base1_1349_U)), (List.take 32 (List.drop 96 base1_1349_U))]) base1_1349_ok rfl ?_ base1_1349_leafM_ok ?_ base1_1349_rest
  · rw [base1_1349_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1349_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1349_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1349_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_1349_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1350. A private group that is empty is not listed. -/
def base1_1350 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 4}, {3, 5}, {4, 5}, {1, 2, 4}],
   [8, 4, 4, 3, 3, 2, 1, 2, 1, 3, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_1350_nz : NeZero base1_1350.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_1350_U : List (Fin base1_1350.n × Fin base1_1350.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((1 : Fin 12), (11 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (7 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (8 : Fin 12)), ((3 : Fin 12), (9 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (8 : Fin 12)), ((4 : Fin 12), (10 : Fin 12)), ((4 : Fin 12), (11 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (9 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (8 : Fin 12)), ((6 : Fin 12), (11 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (2 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (10 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (3 : Fin 12)), ((8 : Fin 12), (4 : Fin 12)), ((8 : Fin 12), (6 : Fin 12)), ((8 : Fin 12), (7 : Fin 12)), ((8 : Fin 12), (9 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (3 : Fin 12)), ((9 : Fin 12), (5 : Fin 12)), ((9 : Fin 12), (7 : Fin 12)), ((9 : Fin 12), (8 : Fin 12)), ((9 : Fin 12), (11 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (4 : Fin 12)), ((10 : Fin 12), (7 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (1 : Fin 12)), ((11 : Fin 12), (4 : Fin 12)), ((11 : Fin 12), (6 : Fin 12)), ((11 : Fin 12), (9 : Fin 12))]

theorem base1_1350_unknowns : base1_1350.unknownList = base1_1350_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_1350_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 4 6), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 1), (.pos (.floor {3, 5} [0, 4, 6, 9]), 1),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.sees 0 4 [5, 8, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_1350_leafM : List (List ℕ) :=
  [[], [], [9], [], [], [593], [], [], [], [], [3360]]

/-- The masks are those of the entries. -/
theorem base1_1350_leafM_ok : base1_1350_leafM = base1_1350_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_1350_plainE : base1_1350.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_1350_inj : Function.Injective base1_1350.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_1350_ok : Leaf.okPart base1_1350 [] base1_1350_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_1350_chunk0 : Leaf.unkPartM base1_1350_leaf base1_1350_leafM (List.take 32 base1_1350_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_1350_chunk1 : Leaf.unkPartM base1_1350_leaf base1_1350_leafM (List.take 32 (List.drop 32 base1_1350_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_1350_chunk2 : Leaf.unkPartM base1_1350_leaf base1_1350_leafM (List.take 32 (List.drop 64 base1_1350_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_1350_chunk3 : Leaf.unkPartM base1_1350_leaf base1_1350_leafM (List.take 32 (List.drop 96 base1_1350_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_1350_rest : Leaf.restPart base1_1350 base1_1350_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_1350_checked : Leaf.check base1_1350 [] base1_1350_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_1350) (ok := base1_1350_leaf) (chunks := [(List.take 32 base1_1350_U), (List.take 32 (List.drop 32 base1_1350_U)), (List.take 32 (List.drop 64 base1_1350_U)), (List.take 32 (List.drop 96 base1_1350_U))]) base1_1350_ok rfl ?_ base1_1350_leafM_ok ?_ base1_1350_rest
  · rw [base1_1350_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1350_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1350_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1350_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_1350_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1351. A private group that is empty is not listed. -/
def base1_1351 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 5}, {3, 4}, {3, 5}, {4, 5}, {1, 2, 4}],
   [8, 4, 4, 3, 3, 2, 1, 2, 1, 1, 2, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_1351_nz : NeZero base1_1351.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_1351_U : List (Fin base1_1351.n × Fin base1_1351.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (12 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (6 : Fin 13)), ((12 : Fin 13), (10 : Fin 13))]

theorem base1_1351_unknowns : base1_1351.unknownList = base1_1351_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_1351_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 3), 1), (.pos (.cap 4), 1),
    (.pos (.floor {2} [0, 3]), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 2), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 2),
    (.pos (.floor {3, 4} [0, 4, 5, 9]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 2), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7]), 1),
    (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 2),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.sees 0 4 [5, 9, 11, 12]), 1), (.pos (.sees 0 5 [6, 8, 10, 11]), 1),
    (.pos (.sees 3 1 [2, 8, 12]), 1), (.pos (.sees 3 4 [5, 9, 11, 12]), 1), (.pos (.sees 4 1 [2, 8, 12]), 1),
    (.pos (.sees 11 3 [4, 9, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_1351_leafM : List (List ℕ) :=
  [[], [], [], [9], [], [], [561], [], [155], [1113], [], [], [], [6688], [3392], [4356], [6688], [4356], [1552]]

/-- The masks are those of the entries. -/
theorem base1_1351_leafM_ok : base1_1351_leafM = base1_1351_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_1351_plainE : base1_1351.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_1351_inj : Function.Injective base1_1351.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_1351_ok : Leaf.okPart base1_1351 [] base1_1351_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_1351_chunk0 : Leaf.unkPartM base1_1351_leaf base1_1351_leafM (List.take 32 base1_1351_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_1351_chunk1 : Leaf.unkPartM base1_1351_leaf base1_1351_leafM (List.take 32 (List.drop 32 base1_1351_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_1351_chunk2 : Leaf.unkPartM base1_1351_leaf base1_1351_leafM (List.take 32 (List.drop 64 base1_1351_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_1351_chunk3 : Leaf.unkPartM base1_1351_leaf base1_1351_leafM (List.take 32 (List.drop 96 base1_1351_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_1351_rest : Leaf.restPart base1_1351 base1_1351_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_1351_checked : Leaf.check base1_1351 [] base1_1351_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_1351) (ok := base1_1351_leaf) (chunks := [(List.take 32 base1_1351_U), (List.take 32 (List.drop 32 base1_1351_U)), (List.take 32 (List.drop 64 base1_1351_U)), (List.take 32 (List.drop 96 base1_1351_U))]) base1_1351_ok rfl ?_ base1_1351_leafM_ok ?_ base1_1351_rest
  · rw [base1_1351_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1351_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1351_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1351_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_1351_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1352. A private group that is empty is not listed. -/
def base1_1352 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {3, 4}, {3, 5}, {4, 5}, {1, 2, 5}],
   [8, 4, 4, 3, 3, 2, 1, 2, 1, 1, 1, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_1352_nz : NeZero base1_1352.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_1352_U : List (Fin base1_1352.n × Fin base1_1352.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (9 : Fin 13))]

theorem base1_1352_unknowns : base1_1352.unknownList = base1_1352_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_1352_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 4), 1),
    (.pos (.paircap 5 6), 1), (.pos (.paircap 5 10), 1), (.pos (.paircap 6 9), 1),
    (.pos (.paircap 9 12), 1), (.pos (.floor {2} [0, 3]), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 2),
    (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 2), (.pos (.impossibleFloor {1, 3} [0, 2, 4, 8]), 2), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 2),
    (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 8]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 9, 10, 11]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 5), 1),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.pair 1 5 (none : Option (Fin 13))), 1), (.pos (.nosilent 0 8 2 4), 1),
    (.pos (.sees 0 5 [6, 10, 11, 12]), 1), (.pos (.sees 1 5 [6, 10, 11, 12]), 1), (.pos (.sees 12 3 [4, 8, 9, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_1352_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [9], [], [], [], [], [279], [155], [3697], [], [], [], [], [], [], [7232], [7232], [1808]]

/-- The masks are those of the entries. -/
theorem base1_1352_leafM_ok : base1_1352_leafM = base1_1352_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_1352_plainE : base1_1352.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_1352_inj : Function.Injective base1_1352.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_1352_ok : Leaf.okPart base1_1352 [] base1_1352_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_1352_chunk0 : Leaf.unkPartM base1_1352_leaf base1_1352_leafM (List.take 32 base1_1352_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_1352_chunk1 : Leaf.unkPartM base1_1352_leaf base1_1352_leafM (List.take 32 (List.drop 32 base1_1352_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_1352_chunk2 : Leaf.unkPartM base1_1352_leaf base1_1352_leafM (List.take 32 (List.drop 64 base1_1352_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_1352_chunk3 : Leaf.unkPartM base1_1352_leaf base1_1352_leafM (List.take 32 (List.drop 96 base1_1352_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_1352_rest : Leaf.restPart base1_1352 base1_1352_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_1352_checked : Leaf.check base1_1352 [] base1_1352_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_1352) (ok := base1_1352_leaf) (chunks := [(List.take 32 base1_1352_U), (List.take 32 (List.drop 32 base1_1352_U)), (List.take 32 (List.drop 64 base1_1352_U)), (List.take 32 (List.drop 96 base1_1352_U))]) base1_1352_ok rfl ?_ base1_1352_leafM_ok ?_ base1_1352_rest
  · rw [base1_1352_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1352_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1352_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1352_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_1352_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1353. A private group that is empty is not listed. -/
def base1_1353 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 4}, {3, 4}, {3, 5}, {4, 5}, {1, 2, 5}],
   [8, 4, 4, 3, 3, 2, 1, 2, 1, 1, 2, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_1353_nz : NeZero base1_1353.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_1353_U : List (Fin base1_1353.n × Fin base1_1353.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (9 : Fin 13))]

theorem base1_1353_unknowns : base1_1353.unknownList = base1_1353_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_1353_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 3), 1), (.pos (.cap 4), 1),
    (.pos (.cap 5), 1), (.pos (.paircap 6 9), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 2),
    (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 2), (.pos (.floor {1, 4} [0, 2, 5, 8]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 2),
    (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 9]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 9, 10, 11]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.pair 1 5 (none : Option (Fin 13))), 1), (.pos (.nosilent 0 8 2 5), 1),
    (.pos (.sees 0 5 [6, 10, 11, 12]), 1), (.pos (.sees 3 1 [2, 8, 12]), 1), (.pos (.sees 3 5 [6, 10, 11, 12]), 1),
    (.pos (.sees 4 1 [2, 8, 12]), 1), (.pos (.sees 5 2 [3, 7, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_1353_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [293], [], [155], [569], [3697], [], [], [], [], [], [], [7232], [4356], [7232], [4356], [4232]]

/-- The masks are those of the entries. -/
theorem base1_1353_leafM_ok : base1_1353_leafM = base1_1353_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_1353_plainE : base1_1353.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_1353_inj : Function.Injective base1_1353.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_1353_ok : Leaf.okPart base1_1353 [] base1_1353_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_1353_chunk0 : Leaf.unkPartM base1_1353_leaf base1_1353_leafM (List.take 32 base1_1353_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_1353_chunk1 : Leaf.unkPartM base1_1353_leaf base1_1353_leafM (List.take 32 (List.drop 32 base1_1353_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_1353_chunk2 : Leaf.unkPartM base1_1353_leaf base1_1353_leafM (List.take 32 (List.drop 64 base1_1353_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_1353_chunk3 : Leaf.unkPartM base1_1353_leaf base1_1353_leafM (List.take 32 (List.drop 96 base1_1353_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_1353_rest : Leaf.restPart base1_1353 base1_1353_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_1353_checked : Leaf.check base1_1353 [] base1_1353_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_1353) (ok := base1_1353_leaf) (chunks := [(List.take 32 base1_1353_U), (List.take 32 (List.drop 32 base1_1353_U)), (List.take 32 (List.drop 64 base1_1353_U)), (List.take 32 (List.drop 96 base1_1353_U))]) base1_1353_ok rfl ?_ base1_1353_leafM_ok ?_ base1_1353_rest
  · rw [base1_1353_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1353_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1353_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1353_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_1353_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1354. A private group that is empty is not listed. -/
def base1_1354 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 5}, {3, 4}, {3, 5}, {4, 5}, {1, 2, 5}],
   [8, 4, 4, 3, 3, 2, 1, 2, 1, 2, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_1354_nz : NeZero base1_1354.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_1354_U : List (Fin base1_1354.n × Fin base1_1354.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (9 : Fin 13))]

theorem base1_1354_unknowns : base1_1354.unknownList = base1_1354_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_1354_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 4 5), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 1), (.pos (.floor {3, 4} [0, 4, 5, 9]), 1),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.sees 0 5 [6, 8, 10, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_1354_leafM : List (List ℕ) :=
  [[], [], [9], [], [], [561], [], [], [], [], [7488]]

/-- The masks are those of the entries. -/
theorem base1_1354_leafM_ok : base1_1354_leafM = base1_1354_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_1354_plainE : base1_1354.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_1354_inj : Function.Injective base1_1354.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_1354_ok : Leaf.okPart base1_1354 [] base1_1354_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_1354_chunk0 : Leaf.unkPartM base1_1354_leaf base1_1354_leafM (List.take 32 base1_1354_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_1354_chunk1 : Leaf.unkPartM base1_1354_leaf base1_1354_leafM (List.take 32 (List.drop 32 base1_1354_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_1354_chunk2 : Leaf.unkPartM base1_1354_leaf base1_1354_leafM (List.take 32 (List.drop 64 base1_1354_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_1354_chunk3 : Leaf.unkPartM base1_1354_leaf base1_1354_leafM (List.take 32 (List.drop 96 base1_1354_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_1354_rest : Leaf.restPart base1_1354 base1_1354_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_1354_checked : Leaf.check base1_1354 [] base1_1354_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_1354) (ok := base1_1354_leaf) (chunks := [(List.take 32 base1_1354_U), (List.take 32 (List.drop 32 base1_1354_U)), (List.take 32 (List.drop 64 base1_1354_U)), (List.take 32 (List.drop 96 base1_1354_U))]) base1_1354_ok rfl ?_ base1_1354_leafM_ok ?_ base1_1354_rest
  · rw [base1_1354_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1354_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1354_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1354_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_1354_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1355. A private group that is empty is not listed. -/
def base1_1355 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {4, 5}, {2, 3, 5}],
   [8, 4, 4, 3, 3, 2, 1, 2, 2, 4, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_1355_nz : NeZero base1_1355.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_1355_U : List (Fin base1_1355.n × Fin base1_1355.n) :=
  [((0 : Fin 11), (0 : Fin 11)), ((0 : Fin 11), (1 : Fin 11)), ((0 : Fin 11), (2 : Fin 11)), ((0 : Fin 11), (3 : Fin 11)), ((0 : Fin 11), (4 : Fin 11)), ((0 : Fin 11), (5 : Fin 11)), ((0 : Fin 11), (6 : Fin 11)), ((0 : Fin 11), (7 : Fin 11)), ((0 : Fin 11), (8 : Fin 11)), ((0 : Fin 11), (9 : Fin 11)), ((0 : Fin 11), (10 : Fin 11)), ((1 : Fin 11), (0 : Fin 11)), ((1 : Fin 11), (2 : Fin 11)), ((1 : Fin 11), (3 : Fin 11)), ((1 : Fin 11), (4 : Fin 11)), ((1 : Fin 11), (5 : Fin 11)), ((1 : Fin 11), (6 : Fin 11)), ((1 : Fin 11), (8 : Fin 11)), ((1 : Fin 11), (9 : Fin 11)), ((1 : Fin 11), (10 : Fin 11)), ((2 : Fin 11), (0 : Fin 11)), ((2 : Fin 11), (1 : Fin 11)), ((2 : Fin 11), (3 : Fin 11)), ((2 : Fin 11), (4 : Fin 11)), ((2 : Fin 11), (5 : Fin 11)), ((2 : Fin 11), (6 : Fin 11)), ((2 : Fin 11), (7 : Fin 11)), ((2 : Fin 11), (9 : Fin 11)), ((2 : Fin 11), (10 : Fin 11)), ((3 : Fin 11), (0 : Fin 11)), ((3 : Fin 11), (1 : Fin 11)), ((3 : Fin 11), (2 : Fin 11)), ((3 : Fin 11), (4 : Fin 11)), ((3 : Fin 11), (5 : Fin 11)), ((3 : Fin 11), (6 : Fin 11)), ((3 : Fin 11), (8 : Fin 11)), ((3 : Fin 11), (9 : Fin 11)), ((4 : Fin 11), (0 : Fin 11)), ((4 : Fin 11), (1 : Fin 11)), ((4 : Fin 11), (2 : Fin 11)), ((4 : Fin 11), (3 : Fin 11)), ((4 : Fin 11), (5 : Fin 11)), ((4 : Fin 11), (6 : Fin 11)), ((4 : Fin 11), (7 : Fin 11)), ((4 : Fin 11), (9 : Fin 11)), ((5 : Fin 11), (0 : Fin 11)), ((5 : Fin 11), (1 : Fin 11)), ((5 : Fin 11), (2 : Fin 11)), ((5 : Fin 11), (3 : Fin 11)), ((5 : Fin 11), (4 : Fin 11)), ((5 : Fin 11), (6 : Fin 11)), ((5 : Fin 11), (7 : Fin 11)), ((5 : Fin 11), (8 : Fin 11)), ((5 : Fin 11), (10 : Fin 11)), ((6 : Fin 11), (0 : Fin 11)), ((6 : Fin 11), (1 : Fin 11)), ((6 : Fin 11), (2 : Fin 11)), ((6 : Fin 11), (3 : Fin 11)), ((6 : Fin 11), (4 : Fin 11)), ((6 : Fin 11), (5 : Fin 11)), ((6 : Fin 11), (7 : Fin 11)), ((6 : Fin 11), (8 : Fin 11)), ((7 : Fin 11), (0 : Fin 11)), ((7 : Fin 11), (2 : Fin 11)), ((7 : Fin 11), (4 : Fin 11)), ((7 : Fin 11), (5 : Fin 11)), ((7 : Fin 11), (6 : Fin 11)), ((7 : Fin 11), (8 : Fin 11)), ((7 : Fin 11), (9 : Fin 11)), ((8 : Fin 11), (0 : Fin 11)), ((8 : Fin 11), (1 : Fin 11)), ((8 : Fin 11), (3 : Fin 11)), ((8 : Fin 11), (5 : Fin 11)), ((8 : Fin 11), (6 : Fin 11)), ((8 : Fin 11), (7 : Fin 11)), ((8 : Fin 11), (9 : Fin 11)), ((9 : Fin 11), (0 : Fin 11)), ((9 : Fin 11), (1 : Fin 11)), ((9 : Fin 11), (2 : Fin 11)), ((9 : Fin 11), (3 : Fin 11)), ((9 : Fin 11), (4 : Fin 11)), ((9 : Fin 11), (7 : Fin 11)), ((9 : Fin 11), (8 : Fin 11)), ((10 : Fin 11), (0 : Fin 11)), ((10 : Fin 11), (1 : Fin 11)), ((10 : Fin 11), (2 : Fin 11)), ((10 : Fin 11), (5 : Fin 11))]

theorem base1_1355_unknowns : base1_1355.unknownList = base1_1355_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_1355_leaf : List (Row 11 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 3), 1), (.pos (.cap 4), 1),
    (.pos (.paircap 5 6), 2), (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 2), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 2),
    (.pos (.impossibleFloor {1, 3} [0, 2, 4, 8]), 2), (.pos (.floor {4, 5} [0, 5, 6, 9]), 2), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 2),
    (.pos (.impossibleFloor {0, 1, 3} [0, 1, 2, 4, 8]), 2), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8]), 1),
    (.pos (.impossibleFloor {0, 1, 2, 3} [0, 1, 2, 3, 4, 7, 8]), 2), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.pair 3 5 (none : Option (Fin 11))), 1), (.pos (.sees 0 2 [3, 7, 10]), 1), (.pos (.sees 0 3 [4, 8, 10]), 1),
    (.pos (.sees 3 5 [6, 9, 10]), 1), (.pos (.sees 4 4 [5, 9]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_1355_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [609], [], [], [155], [285], [], [], [], [], [1160], [1296], [1600], [544]]

/-- The masks are those of the entries. -/
theorem base1_1355_leafM_ok : base1_1355_leafM = base1_1355_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_1355_plainE : base1_1355.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_1355_inj : Function.Injective base1_1355.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_1355_ok : Leaf.okPart base1_1355 [] base1_1355_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_1355_chunk0 : Leaf.unkPartM base1_1355_leaf base1_1355_leafM (List.take 32 base1_1355_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_1355_chunk1 : Leaf.unkPartM base1_1355_leaf base1_1355_leafM (List.take 32 (List.drop 32 base1_1355_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_1355_chunk2 : Leaf.unkPartM base1_1355_leaf base1_1355_leafM (List.take 32 (List.drop 64 base1_1355_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_1355_rest : Leaf.restPart base1_1355 base1_1355_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_1355_checked : Leaf.check base1_1355 [] base1_1355_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_1355) (ok := base1_1355_leaf) (chunks := [(List.take 32 base1_1355_U), (List.take 32 (List.drop 32 base1_1355_U)), (List.take 32 (List.drop 64 base1_1355_U))]) base1_1355_ok rfl ?_ base1_1355_leafM_ok ?_ base1_1355_rest
  · rw [base1_1355_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1355_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1355_chunk1
    rcases List.mem_singleton.mp hc with rfl
    exact base1_1355_chunk2

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1356. A private group that is empty is not listed. -/
def base1_1356 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {3, 5}, {4, 5}, {2, 4, 5}],
   [8, 4, 4, 3, 3, 2, 1, 2, 2, 1, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_1356_nz : NeZero base1_1356.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_1356_U : List (Fin base1_1356.n × Fin base1_1356.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((1 : Fin 12), (11 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (7 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((2 : Fin 12), (11 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (8 : Fin 12)), ((3 : Fin 12), (9 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (10 : Fin 12)), ((4 : Fin 12), (11 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (9 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (2 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (10 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (3 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (6 : Fin 12)), ((8 : Fin 12), (7 : Fin 12)), ((8 : Fin 12), (10 : Fin 12)), ((8 : Fin 12), (11 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (3 : Fin 12)), ((9 : Fin 12), (5 : Fin 12)), ((9 : Fin 12), (7 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (4 : Fin 12)), ((10 : Fin 12), (7 : Fin 12)), ((10 : Fin 12), (8 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (1 : Fin 12)), ((11 : Fin 12), (2 : Fin 12)), ((11 : Fin 12), (4 : Fin 12)), ((11 : Fin 12), (8 : Fin 12))]

theorem base1_1356_unknowns : base1_1356.unknownList = base1_1356_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_1356_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 3), 3), (.pos (.cap 4), 2),
    (.pos (.paircap 5 6), 3), (.pos (.paircap 5 9), 2), (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 4),
    (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 4), (.pos (.innerFloor {0, 2} [0, 1, 3, 7]), 1), (.pos (.impossibleFloor {1, 3} [0, 2, 4, 8]), 4),
    (.pos (.innerFloor {1, 3} [0, 2, 4, 8]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 4), (.pos (.impossibleFloor {0, 1, 3} [0, 1, 2, 4, 8]), 4),
    (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7]), 2), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 10, 11]), 1),
    (.pos (.impossibleFloor {0, 1, 2, 3} [0, 1, 2, 3, 4, 7, 8]), 4), (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 9, 10, 11]), 2), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 2), (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 3), 1),
    (.pos (.nosilent 0 8 2 4), 2), (.pos (.sees 0 5 [6, 9, 10, 11]), 1), (.pos (.sees 3 1 [2, 8]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_1356_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [139], [], [277], [], [], [155], [285], [3177], [], [3705], [], [], [], [], [], [3648], [260]]

/-- The masks are those of the entries. -/
theorem base1_1356_leafM_ok : base1_1356_leafM = base1_1356_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_1356_plainE : base1_1356.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_1356_inj : Function.Injective base1_1356.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_1356_ok : Leaf.okPart base1_1356 [] base1_1356_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_1356_chunk0 : Leaf.unkPartM base1_1356_leaf base1_1356_leafM (List.take 32 base1_1356_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_1356_chunk1 : Leaf.unkPartM base1_1356_leaf base1_1356_leafM (List.take 32 (List.drop 32 base1_1356_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_1356_chunk2 : Leaf.unkPartM base1_1356_leaf base1_1356_leafM (List.take 32 (List.drop 64 base1_1356_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_1356_chunk3 : Leaf.unkPartM base1_1356_leaf base1_1356_leafM (List.take 32 (List.drop 96 base1_1356_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_1356_rest : Leaf.restPart base1_1356 base1_1356_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_1356_checked : Leaf.check base1_1356 [] base1_1356_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_1356) (ok := base1_1356_leaf) (chunks := [(List.take 32 base1_1356_U), (List.take 32 (List.drop 32 base1_1356_U)), (List.take 32 (List.drop 64 base1_1356_U)), (List.take 32 (List.drop 96 base1_1356_U))]) base1_1356_ok rfl ?_ base1_1356_leafM_ok ?_ base1_1356_rest
  · rw [base1_1356_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1356_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1356_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1356_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_1356_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1357. A private group that is empty is not listed. -/
def base1_1357 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {2, 5}, {3, 5}, {4, 5}, {1, 3, 4}],
   [8, 4, 4, 3, 3, 2, 1, 2, 1, 1, 1, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_1357_nz : NeZero base1_1357.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_1357_U : List (Fin base1_1357.n × Fin base1_1357.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (6 : Fin 13)), ((12 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (9 : Fin 13))]

theorem base1_1357_unknowns : base1_1357.unknownList = base1_1357_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_1357_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {2} [0, 3]), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 1), (.pos (.impossibleFloor {1, 3} [0, 2, 4, 8]), 1),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 3), 1), (.pos (.nosilent 0 8 2 4), 1),
    (.pos (.sees 0 5 [6, 9, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_1357_leafM : List (List ℕ) :=
  [[], [9], [17], [], [], [], [], [], [], [], [], [], [3648]]

/-- The masks are those of the entries. -/
theorem base1_1357_leafM_ok : base1_1357_leafM = base1_1357_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_1357_plainE : base1_1357.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_1357_inj : Function.Injective base1_1357.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_1357_ok : Leaf.okPart base1_1357 [] base1_1357_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_1357_chunk0 : Leaf.unkPartM base1_1357_leaf base1_1357_leafM (List.take 32 base1_1357_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_1357_chunk1 : Leaf.unkPartM base1_1357_leaf base1_1357_leafM (List.take 32 (List.drop 32 base1_1357_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_1357_chunk2 : Leaf.unkPartM base1_1357_leaf base1_1357_leafM (List.take 32 (List.drop 64 base1_1357_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_1357_chunk3 : Leaf.unkPartM base1_1357_leaf base1_1357_leafM (List.take 32 (List.drop 96 base1_1357_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_1357_rest : Leaf.restPart base1_1357 base1_1357_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_1357_checked : Leaf.check base1_1357 [] base1_1357_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_1357) (ok := base1_1357_leaf) (chunks := [(List.take 32 base1_1357_U), (List.take 32 (List.drop 32 base1_1357_U)), (List.take 32 (List.drop 64 base1_1357_U)), (List.take 32 (List.drop 96 base1_1357_U))]) base1_1357_ok rfl ?_ base1_1357_leafM_ok ?_ base1_1357_rest
  · rw [base1_1357_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1357_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1357_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1357_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_1357_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1358. A private group that is empty is not listed. -/
def base1_1358 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {2, 3}, {4, 5}, {1, 3, 5}],
   [8, 4, 4, 3, 3, 2, 1, 2, 1, 1, 4, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_1358_nz : NeZero base1_1358.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_1358_U : List (Fin base1_1358.n × Fin base1_1358.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((1 : Fin 12), (11 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (7 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (8 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (11 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (10 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (9 : Fin 12)), ((5 : Fin 12), (11 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (8 : Fin 12)), ((6 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (2 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (10 : Fin 12)), ((7 : Fin 12), (11 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (3 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (6 : Fin 12)), ((8 : Fin 12), (7 : Fin 12)), ((8 : Fin 12), (10 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (5 : Fin 12)), ((9 : Fin 12), (6 : Fin 12)), ((9 : Fin 12), (10 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (4 : Fin 12)), ((10 : Fin 12), (7 : Fin 12)), ((10 : Fin 12), (8 : Fin 12)), ((10 : Fin 12), (9 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (1 : Fin 12)), ((11 : Fin 12), (3 : Fin 12)), ((11 : Fin 12), (5 : Fin 12)), ((11 : Fin 12), (7 : Fin 12))]

theorem base1_1358_unknowns : base1_1358.unknownList = base1_1358_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_1358_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 3), 1), (.pos (.paircap 5 6), 2),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 2), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 2), (.pos (.innerFloor {0, 2} [0, 1, 3, 7]), 1),
    (.pos (.impossibleFloor {1, 3} [0, 2, 4, 8]), 2), (.pos (.floor {2, 3} [0, 3, 4, 9]), 1), (.pos (.floor {4, 5} [0, 5, 6, 10]), 2),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 2), (.pos (.impossibleFloor {0, 2, 3} [0, 1, 3, 4, 7, 9]), 2), (.pos (.impossibleFloor {0, 1, 2, 3} [0, 1, 2, 3, 4, 7, 8, 9]), 2),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 2), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.nosilent 0 8 2 4), 1), (.pos (.sees 0 3 [4, 8, 9, 11]), 1),
    (.pos (.sees 3 1 [2, 8, 11]), 1), (.pos (.sees 3 4 [5, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_1358_leafM : List (List ℕ) :=
  [[], [], [], [], [], [139], [], [537], [1121], [], [], [], [], [], [], [], [], [2832], [2308], [1056]]

/-- The masks are those of the entries. -/
theorem base1_1358_leafM_ok : base1_1358_leafM = base1_1358_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_1358_plainE : base1_1358.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_1358_inj : Function.Injective base1_1358.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_1358_ok : Leaf.okPart base1_1358 [] base1_1358_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_1358_chunk0 : Leaf.unkPartM base1_1358_leaf base1_1358_leafM (List.take 32 base1_1358_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_1358_chunk1 : Leaf.unkPartM base1_1358_leaf base1_1358_leafM (List.take 32 (List.drop 32 base1_1358_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_1358_chunk2 : Leaf.unkPartM base1_1358_leaf base1_1358_leafM (List.take 32 (List.drop 64 base1_1358_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_1358_chunk3 : Leaf.unkPartM base1_1358_leaf base1_1358_leafM (List.take 32 (List.drop 96 base1_1358_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_1358_rest : Leaf.restPart base1_1358 base1_1358_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_1358_checked : Leaf.check base1_1358 [] base1_1358_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_1358) (ok := base1_1358_leaf) (chunks := [(List.take 32 base1_1358_U), (List.take 32 (List.drop 32 base1_1358_U)), (List.take 32 (List.drop 64 base1_1358_U)), (List.take 32 (List.drop 96 base1_1358_U))]) base1_1358_ok rfl ?_ base1_1358_leafM_ok ?_ base1_1358_rest
  · rw [base1_1358_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1358_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1358_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1358_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_1358_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1359. A private group that is empty is not listed. -/
def base1_1359 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {2, 4}, {3, 5}, {4, 5}, {1, 3, 5}],
   [8, 4, 4, 3, 3, 2, 1, 2, 1, 1, 1, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_1359_nz : NeZero base1_1359.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_1359_U : List (Fin base1_1359.n × Fin base1_1359.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (9 : Fin 13))]

theorem base1_1359_unknowns : base1_1359.unknownList = base1_1359_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_1359_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 1), 1), (.pos (.cap 3), 1),
    (.pos (.cap 4), 1), (.pos (.cap 5), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 3),
    (.pos (.impossibleFloor {0, 2} [0, 1, 3, 7]), 3), (.pos (.floor {1, 2} [0, 2, 3]), 1), (.pos (.impossibleFloor {1, 3} [0, 2, 4, 8]), 3),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 3), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 8]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7]), 1),
    (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 7, 9]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 9]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 10, 11]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 5), 1),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.pair 1 5 (none : Option (Fin 13))), 1), (.pos (.nosilent 0 8 2 4), 2),
    (.pos (.sees 0 5 [6, 10, 11, 12]), 2), (.pos (.sees 1 5 [6, 10, 11, 12]), 1), (.pos (.sees 3 5 [6, 10, 11, 12]), 1),
    (.pos (.sees 5 1 [2, 8, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_1359_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [13], [], [], [279], [155], [683], [569], [3185], [], [], [], [], [], [], [7232], [7232], [7232], [4356]]

/-- The masks are those of the entries. -/
theorem base1_1359_leafM_ok : base1_1359_leafM = base1_1359_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_1359_plainE : base1_1359.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_1359_inj : Function.Injective base1_1359.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_1359_ok : Leaf.okPart base1_1359 [] base1_1359_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_1359_chunk0 : Leaf.unkPartM base1_1359_leaf base1_1359_leafM (List.take 32 base1_1359_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_1359_chunk1 : Leaf.unkPartM base1_1359_leaf base1_1359_leafM (List.take 32 (List.drop 32 base1_1359_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_1359_chunk2 : Leaf.unkPartM base1_1359_leaf base1_1359_leafM (List.take 32 (List.drop 64 base1_1359_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_1359_chunk3 : Leaf.unkPartM base1_1359_leaf base1_1359_leafM (List.take 32 (List.drop 96 base1_1359_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_1359_rest : Leaf.restPart base1_1359 base1_1359_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_1359_checked : Leaf.check base1_1359 [] base1_1359_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_1359) (ok := base1_1359_leaf) (chunks := [(List.take 32 base1_1359_U), (List.take 32 (List.drop 32 base1_1359_U)), (List.take 32 (List.drop 64 base1_1359_U)), (List.take 32 (List.drop 96 base1_1359_U))]) base1_1359_ok rfl ?_ base1_1359_leafM_ok ?_ base1_1359_rest
  · rw [base1_1359_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1359_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1359_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_1359_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_1359_chunk3

end Erdos151
