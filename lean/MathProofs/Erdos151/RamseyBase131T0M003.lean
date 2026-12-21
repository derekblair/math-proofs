import MathProofs.Erdos151.RamseyClassFast

/-! Representatives 60 to 79 of the count triple (8, 16, 36) at 131 edges.
Every representative is a configuration with one leaf whose certificate the kernel
checks in parts: the entries, the unknowns in chunks (by the values of their positions and
the bit masks of their lists), and the remaining conditions. The unknowns are listed once;
the chunks are cuts of that list. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
representative 60. A private group may be empty. -/
def base0_0060 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 5}, {2, 3}, {2, 5}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 3, 0, 2, 1, 2, 1, 1, 3], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0060_nz : NeZero base0_0060.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0060_U : List (Fin base0_0060.n × Fin base0_0060.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (9 : Fin 13))]

theorem base0_0060_unknowns : base0_0060.unknownList = base0_0060_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0060_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 1), 1), (.pos (.cap 3), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {2, 3} [0, 3, 4, 9]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1),
    (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 9]), 1), (.pos (.contact 0 5), 1), (.pos (.pair 1 5 (none : Option (Fin 13))), 1),
    (.pos (.sees 0 5 [6, 8, 10, 11, 12]), 1), (.pos (.sees 1 5 [6, 8, 10, 11, 12]), 1), (.pos (.sees 3 4 [5, 12]), 1),
    (.pos (.sees 11 2 [3, 9, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0060_leafM : List (List ℕ) :=
  [[], [], [], [], [], [143], [539], [], [], [7488], [7488], [4128], [1544]]

/-- The masks are those of the entries. -/
theorem base0_0060_leafM_ok : base0_0060_leafM = base0_0060_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base0_0060_plainE : base0_0060.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0060_inj : Function.Injective base0_0060.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0060_ok : Leaf.okPart base0_0060 [] base0_0060_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0060_chunk0 : Leaf.unkPartM base0_0060_leaf base0_0060_leafM (List.take 32 base0_0060_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0060_chunk1 : Leaf.unkPartM base0_0060_leaf base0_0060_leafM (List.take 32 (List.drop 32 base0_0060_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0060_chunk2 : Leaf.unkPartM base0_0060_leaf base0_0060_leafM (List.take 32 (List.drop 64 base0_0060_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0060_chunk3 : Leaf.unkPartM base0_0060_leaf base0_0060_leafM (List.take 32 (List.drop 96 base0_0060_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0060_rest : Leaf.restPart base0_0060 base0_0060_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0060_checked : Leaf.check base0_0060 [] base0_0060_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0060) (ok := base0_0060_leaf) (chunks := [(List.take 32 base0_0060_U), (List.take 32 (List.drop 32 base0_0060_U)), (List.take 32 (List.drop 64 base0_0060_U)), (List.take 32 (List.drop 96 base0_0060_U))]) base0_0060_ok rfl ?_ base0_0060_leafM_ok ?_ base0_0060_rest
  · rw [base0_0060_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0060_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0060_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0060_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0060_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 61. A private group may be empty. -/
def base0_0061 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 5}, {2, 3}, {2, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 2, 1, 1, 2, 2, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0061_nz : NeZero base0_0061.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0061_U : List (Fin base0_0061.n × Fin base0_0061.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (9 : Fin 13))]

theorem base0_0061_unknowns : base0_0061.unknownList = base0_0061_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0061_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 3), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1),
    (.pos (.floor {2, 3} [0, 3, 4, 9]), 1), (.pos (.floor {2, 4} [0, 3, 5, 10]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.pair 2 3 (none : Option (Fin 13))), 1),
    (.pos (.sees 0 5 [6, 8, 11, 12]), 1), (.pos (.sees 3 0 [1, 7]), 1), (.pos (.sees 3 5 [6, 8, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0061_leafM : List (List ℕ) :=
  [[], [], [], [537], [1065], [], [], [], [], [6464], [130], [6464]]

/-- The masks are those of the entries. -/
theorem base0_0061_leafM_ok : base0_0061_leafM = base0_0061_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base0_0061_plainE : base0_0061.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0061_inj : Function.Injective base0_0061.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0061_ok : Leaf.okPart base0_0061 [] base0_0061_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0061_chunk0 : Leaf.unkPartM base0_0061_leaf base0_0061_leafM (List.take 32 base0_0061_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0061_chunk1 : Leaf.unkPartM base0_0061_leaf base0_0061_leafM (List.take 32 (List.drop 32 base0_0061_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0061_chunk2 : Leaf.unkPartM base0_0061_leaf base0_0061_leafM (List.take 32 (List.drop 64 base0_0061_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0061_chunk3 : Leaf.unkPartM base0_0061_leaf base0_0061_leafM (List.take 32 (List.drop 96 base0_0061_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0061_rest : Leaf.restPart base0_0061 base0_0061_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0061_checked : Leaf.check base0_0061 [] base0_0061_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0061) (ok := base0_0061_leaf) (chunks := [(List.take 32 base0_0061_U), (List.take 32 (List.drop 32 base0_0061_U)), (List.take 32 (List.drop 64 base0_0061_U)), (List.take 32 (List.drop 96 base0_0061_U))]) base0_0061_ok rfl ?_ base0_0061_leafM_ok ?_ base0_0061_rest
  · rw [base0_0061_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0061_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0061_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0061_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0061_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 62. A private group may be empty. -/
def base0_0062 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 5}, {2, 3}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 2, 1, 1, 1, 1, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0062_nz : NeZero base0_0062.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0062_U : List (Fin base0_0062.n × Fin base0_0062.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (8 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (1 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (12 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (6 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (11 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (9 : Fin 15))]

theorem base0_0062_unknowns : base0_0062.unknownList = base0_0062_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0062_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 2), 2), (.pos (.cap 3), 1),
    (.pos (.cap 4), 1), (.pos (.cap 5), 1), (.pos (.cap 6), 1),
    (.pos (.cap 8), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 3), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1),
    (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 9, 10, 12]), 1), (.pos (.floor {1, 2, 3, 5} [0, 2, 3, 4, 6, 8, 9, 11, 13]), 1),
    (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 8, 10, 11, 14]), 1), (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 8, 12, 13, 14]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 9 3 4), 1),
    (.pos (.sees 0 5 [6, 8, 11, 13, 14]), 1), (.pos (.sees 5 0 [1, 7]), 1), (.pos (.sees 6 0 [1, 7]), 1),
    (.pos (.sees 8 0 [1, 7]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0062_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [143], [151], [5689], [11101], [19821], [29045], [], [], [], [], [26944], [130], [130], [130]]

/-- The masks are those of the entries. -/
theorem base0_0062_leafM_ok : base0_0062_leafM = base0_0062_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base0_0062_plainE : base0_0062.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0062_inj : Function.Injective base0_0062.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0062_ok : Leaf.okPart base0_0062 [] base0_0062_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0062_chunk0 : Leaf.unkPartM base0_0062_leaf base0_0062_leafM (List.take 32 base0_0062_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0062_chunk1 : Leaf.unkPartM base0_0062_leaf base0_0062_leafM (List.take 32 (List.drop 32 base0_0062_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0062_chunk2 : Leaf.unkPartM base0_0062_leaf base0_0062_leafM (List.take 32 (List.drop 64 base0_0062_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0062_chunk3 : Leaf.unkPartM base0_0062_leaf base0_0062_leafM (List.take 32 (List.drop 96 base0_0062_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0062_chunk4 : Leaf.unkPartM base0_0062_leaf base0_0062_leafM (List.take 32 (List.drop 128 base0_0062_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0062_rest : Leaf.restPart base0_0062 base0_0062_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0062_checked : Leaf.check base0_0062 [] base0_0062_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0062) (ok := base0_0062_leaf) (chunks := [(List.take 32 base0_0062_U), (List.take 32 (List.drop 32 base0_0062_U)), (List.take 32 (List.drop 64 base0_0062_U)), (List.take 32 (List.drop 96 base0_0062_U)), (List.take 32 (List.drop 128 base0_0062_U))]) base0_0062_ok rfl ?_ base0_0062_leafM_ok ?_ base0_0062_rest
  · rw [base0_0062_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0062_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0062_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0062_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0062_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0062_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 63. A private group may be empty. -/
def base0_0063 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 5}, {2, 3}, {2, 4}, {2, 5}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 3, 0, 2, 1, 1, 1, 1, 2, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0063_nz : NeZero base0_0063.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0063_U : List (Fin base0_0063.n × Fin base0_0063.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base0_0063_unknowns : base0_0063.unknownList = base0_0063_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0063_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 1), 2), (.pos (.cap 3), 2),
    (.pos (.floor {4} [0, 5]), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 4), (.pos (.floor {0, 4} [0, 1, 5]), 1),
    (.pos (.floor {2, 3} [0, 3, 4, 9]), 2), (.pos (.floor {2, 4} [0, 3, 5, 10]), 2), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 2),
    (.pos (.contact 0 1), 3), (.pos (.contact 0 2), 2), (.pos (.contact 0 4), 2),
    (.pos (.nosilent 0 7 1 2), 2), (.pos (.pair 1 3 (none : Option (Fin 14))), 1), (.pos (.pair 1 4 (none : Option (Fin 14))), 1),
    (.pos (.nosilent 0 9 3 4), 2), (.pos (.nosilent 0 10 3 5), 2), (.pos (.sees 0 5 [6, 8, 11, 12, 13]), 4),
    (.pos (.sees 1 2 [3, 9, 10, 11]), 1), (.pos (.sees 1 3 [4, 9, 12]), 1), (.pos (.sees 1 4 [5, 10, 13]), 1),
    (.pos (.sees 1 5 [6, 8, 11, 12, 13]), 1), (.pos (.sees 3 5 [6, 8, 11, 12, 13]), 2), (.pos (.sees 8 0 [1, 7]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0063_leafM : List (List ℕ) :=
  [[], [], [], [33], [], [35], [537], [1065], [143], [], [], [], [], [], [], [], [], [14656], [3592], [4624], [9248], [14656], [14656], [130]]

/-- The masks are those of the entries. -/
theorem base0_0063_leafM_ok : base0_0063_leafM = base0_0063_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base0_0063_plainE : base0_0063.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0063_inj : Function.Injective base0_0063.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0063_ok : Leaf.okPart base0_0063 [] base0_0063_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0063_chunk0 : Leaf.unkPartM base0_0063_leaf base0_0063_leafM (List.take 32 base0_0063_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0063_chunk1 : Leaf.unkPartM base0_0063_leaf base0_0063_leafM (List.take 32 (List.drop 32 base0_0063_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0063_chunk2 : Leaf.unkPartM base0_0063_leaf base0_0063_leafM (List.take 32 (List.drop 64 base0_0063_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0063_chunk3 : Leaf.unkPartM base0_0063_leaf base0_0063_leafM (List.take 32 (List.drop 96 base0_0063_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0063_chunk4 : Leaf.unkPartM base0_0063_leaf base0_0063_leafM (List.take 32 (List.drop 128 base0_0063_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0063_rest : Leaf.restPart base0_0063 base0_0063_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0063_checked : Leaf.check base0_0063 [] base0_0063_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0063) (ok := base0_0063_leaf) (chunks := [(List.take 32 base0_0063_U), (List.take 32 (List.drop 32 base0_0063_U)), (List.take 32 (List.drop 64 base0_0063_U)), (List.take 32 (List.drop 96 base0_0063_U)), (List.take 32 (List.drop 128 base0_0063_U))]) base0_0063_ok rfl ?_ base0_0063_leafM_ok ?_ base0_0063_rest
  · rw [base0_0063_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0063_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0063_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0063_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0063_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0063_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 64. A private group may be empty. -/
def base0_0064 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 5}, {2, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 2, 1, 3, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0064_nz : NeZero base0_0064.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0064_U : List (Fin base0_0064.n × Fin base0_0064.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((1 : Fin 12), (11 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((2 : Fin 12), (11 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (8 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (11 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (8 : Fin 12)), ((4 : Fin 12), (9 : Fin 12)), ((4 : Fin 12), (11 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (10 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (10 : Fin 12)), ((7 : Fin 12), (11 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (3 : Fin 12)), ((8 : Fin 12), (4 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (9 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (4 : Fin 12)), ((9 : Fin 12), (6 : Fin 12)), ((9 : Fin 12), (7 : Fin 12)), ((9 : Fin 12), (8 : Fin 12)), ((9 : Fin 12), (10 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (5 : Fin 12)), ((10 : Fin 12), (7 : Fin 12)), ((10 : Fin 12), (9 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (1 : Fin 12)), ((11 : Fin 12), (2 : Fin 12)), ((11 : Fin 12), (3 : Fin 12)), ((11 : Fin 12), (4 : Fin 12)), ((11 : Fin 12), (7 : Fin 12))]

theorem base0_0064_unknowns : base0_0064.unknownList = base0_0064_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0064_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 1), (.pos (.cap 4), 1),
    (.pos (.cap 5), 1), (.pos (.paircap 3 5), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2),
    (.pos (.impossibleFloor {2, 4} [0, 3, 5, 9]), 2), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 1), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9]), 1),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 9]), 1), (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 8, 10, 11]), 1), (.pos (.contact 0 1), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.sees 0 5 [6, 8, 10, 11]), 1), (.pos (.sees 5 0 [1, 7]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0064_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [151], [557], [569], [3445], [], [], [3392], [130]]

/-- The masks are those of the entries. -/
theorem base0_0064_leafM_ok : base0_0064_leafM = base0_0064_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base0_0064_plainE : base0_0064.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0064_inj : Function.Injective base0_0064.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0064_ok : Leaf.okPart base0_0064 [] base0_0064_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0064_chunk0 : Leaf.unkPartM base0_0064_leaf base0_0064_leafM (List.take 32 base0_0064_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0064_chunk1 : Leaf.unkPartM base0_0064_leaf base0_0064_leafM (List.take 32 (List.drop 32 base0_0064_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0064_chunk2 : Leaf.unkPartM base0_0064_leaf base0_0064_leafM (List.take 32 (List.drop 64 base0_0064_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0064_chunk3 : Leaf.unkPartM base0_0064_leaf base0_0064_leafM (List.take 32 (List.drop 96 base0_0064_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0064_rest : Leaf.restPart base0_0064 base0_0064_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0064_checked : Leaf.check base0_0064 [] base0_0064_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0064) (ok := base0_0064_leaf) (chunks := [(List.take 32 base0_0064_U), (List.take 32 (List.drop 32 base0_0064_U)), (List.take 32 (List.drop 64 base0_0064_U)), (List.take 32 (List.drop 96 base0_0064_U))]) base0_0064_ok rfl ?_ base0_0064_leafM_ok ?_ base0_0064_rest
  · rw [base0_0064_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0064_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0064_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0064_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0064_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 65. A private group may be empty. -/
def base0_0065 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 5}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 2, 1, 2, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0065_nz : NeZero base0_0065.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0065_U : List (Fin base0_0065.n × Fin base0_0065.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base0_0065_unknowns : base0_0065.unknownList = base0_0065_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0065_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 1), 2), (.pos (.cap 2), 2),
    (.pos (.cap 3), 2), (.pos (.cap 4), 2), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 4),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 2), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 2), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 9, 11]), 2),
    (.pos (.floor {1, 2, 3, 5} [0, 2, 3, 4, 6, 8, 10, 12]), 2), (.pos (.contact 0 1), 2), (.pos (.pair 1 3 (none : Option (Fin 14))), 1),
    (.pos (.pair 1 4 (none : Option (Fin 14))), 1), (.pos (.pair 1 5 (none : Option (Fin 14))), 1), (.pos (.pair 1 6 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 4 [5, 9, 11, 13]), 2), (.pos (.sees 0 5 [6, 8, 10, 12, 13]), 2), (.pos (.sees 1 2 [3, 9, 10]), 1),
    (.pos (.sees 1 3 [4, 11, 12]), 1), (.pos (.sees 1 4 [5, 9, 11, 13]), 1), (.pos (.sees 1 5 [6, 8, 10, 12, 13]), 1),
    (.pos (.sees 2 4 [5, 9, 11, 13]), 2), (.pos (.sees 8 0 [1, 7]), 1), (.pos (.sees 13 2 [3, 9, 10]), 2),
    (.pos (.sees 13 3 [4, 11, 12]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0065_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [143], [151], [2617], [5469], [], [], [], [], [], [10784], [13632], [1544], [6160], [10784], [13632], [10784], [130], [1544], [6160]]

/-- The masks are those of the entries. -/
theorem base0_0065_leafM_ok : base0_0065_leafM = base0_0065_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base0_0065_plainE : base0_0065.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0065_inj : Function.Injective base0_0065.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0065_ok : Leaf.okPart base0_0065 [] base0_0065_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0065_chunk0 : Leaf.unkPartM base0_0065_leaf base0_0065_leafM (List.take 32 base0_0065_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0065_chunk1 : Leaf.unkPartM base0_0065_leaf base0_0065_leafM (List.take 32 (List.drop 32 base0_0065_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0065_chunk2 : Leaf.unkPartM base0_0065_leaf base0_0065_leafM (List.take 32 (List.drop 64 base0_0065_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0065_chunk3 : Leaf.unkPartM base0_0065_leaf base0_0065_leafM (List.take 32 (List.drop 96 base0_0065_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0065_chunk4 : Leaf.unkPartM base0_0065_leaf base0_0065_leafM (List.take 32 (List.drop 128 base0_0065_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0065_rest : Leaf.restPart base0_0065 base0_0065_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0065_checked : Leaf.check base0_0065 [] base0_0065_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0065) (ok := base0_0065_leaf) (chunks := [(List.take 32 base0_0065_U), (List.take 32 (List.drop 32 base0_0065_U)), (List.take 32 (List.drop 64 base0_0065_U)), (List.take 32 (List.drop 96 base0_0065_U)), (List.take 32 (List.drop 128 base0_0065_U))]) base0_0065_ok rfl ?_ base0_0065_leafM_ok ?_ base0_0065_rest
  · rw [base0_0065_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0065_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0065_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0065_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0065_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0065_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 66. A private group may be empty. -/
def base0_0066 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 3}, {4, 5}],
   [8, 4, 4, 2, 2, 2, 2, 2, 4, 4], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0066_nz : NeZero base0_0066.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0066_U : List (Fin base0_0066.n × Fin base0_0066.n) :=
  [((0 : Fin 10), (0 : Fin 10)), ((0 : Fin 10), (1 : Fin 10)), ((0 : Fin 10), (2 : Fin 10)), ((0 : Fin 10), (3 : Fin 10)), ((0 : Fin 10), (4 : Fin 10)), ((0 : Fin 10), (5 : Fin 10)), ((0 : Fin 10), (6 : Fin 10)), ((0 : Fin 10), (7 : Fin 10)), ((0 : Fin 10), (8 : Fin 10)), ((0 : Fin 10), (9 : Fin 10)), ((1 : Fin 10), (0 : Fin 10)), ((1 : Fin 10), (2 : Fin 10)), ((1 : Fin 10), (3 : Fin 10)), ((1 : Fin 10), (4 : Fin 10)), ((1 : Fin 10), (5 : Fin 10)), ((1 : Fin 10), (6 : Fin 10)), ((1 : Fin 10), (8 : Fin 10)), ((1 : Fin 10), (9 : Fin 10)), ((2 : Fin 10), (0 : Fin 10)), ((2 : Fin 10), (1 : Fin 10)), ((2 : Fin 10), (3 : Fin 10)), ((2 : Fin 10), (4 : Fin 10)), ((2 : Fin 10), (5 : Fin 10)), ((2 : Fin 10), (6 : Fin 10)), ((2 : Fin 10), (8 : Fin 10)), ((2 : Fin 10), (9 : Fin 10)), ((3 : Fin 10), (0 : Fin 10)), ((3 : Fin 10), (1 : Fin 10)), ((3 : Fin 10), (2 : Fin 10)), ((3 : Fin 10), (4 : Fin 10)), ((3 : Fin 10), (5 : Fin 10)), ((3 : Fin 10), (6 : Fin 10)), ((3 : Fin 10), (7 : Fin 10)), ((3 : Fin 10), (9 : Fin 10)), ((4 : Fin 10), (0 : Fin 10)), ((4 : Fin 10), (1 : Fin 10)), ((4 : Fin 10), (2 : Fin 10)), ((4 : Fin 10), (3 : Fin 10)), ((4 : Fin 10), (5 : Fin 10)), ((4 : Fin 10), (6 : Fin 10)), ((4 : Fin 10), (7 : Fin 10)), ((4 : Fin 10), (9 : Fin 10)), ((5 : Fin 10), (0 : Fin 10)), ((5 : Fin 10), (1 : Fin 10)), ((5 : Fin 10), (2 : Fin 10)), ((5 : Fin 10), (3 : Fin 10)), ((5 : Fin 10), (4 : Fin 10)), ((5 : Fin 10), (6 : Fin 10)), ((5 : Fin 10), (7 : Fin 10)), ((5 : Fin 10), (8 : Fin 10)), ((6 : Fin 10), (0 : Fin 10)), ((6 : Fin 10), (1 : Fin 10)), ((6 : Fin 10), (2 : Fin 10)), ((6 : Fin 10), (3 : Fin 10)), ((6 : Fin 10), (4 : Fin 10)), ((6 : Fin 10), (5 : Fin 10)), ((6 : Fin 10), (7 : Fin 10)), ((6 : Fin 10), (8 : Fin 10)), ((7 : Fin 10), (0 : Fin 10)), ((7 : Fin 10), (3 : Fin 10)), ((7 : Fin 10), (4 : Fin 10)), ((7 : Fin 10), (5 : Fin 10)), ((7 : Fin 10), (6 : Fin 10)), ((7 : Fin 10), (8 : Fin 10)), ((7 : Fin 10), (9 : Fin 10)), ((8 : Fin 10), (0 : Fin 10)), ((8 : Fin 10), (1 : Fin 10)), ((8 : Fin 10), (2 : Fin 10)), ((8 : Fin 10), (5 : Fin 10)), ((8 : Fin 10), (6 : Fin 10)), ((8 : Fin 10), (7 : Fin 10)), ((8 : Fin 10), (9 : Fin 10)), ((9 : Fin 10), (0 : Fin 10)), ((9 : Fin 10), (1 : Fin 10)), ((9 : Fin 10), (2 : Fin 10)), ((9 : Fin 10), (3 : Fin 10)), ((9 : Fin 10), (4 : Fin 10)), ((9 : Fin 10), (7 : Fin 10)), ((9 : Fin 10), (8 : Fin 10))]

theorem base0_0066_unknowns : base0_0066.unknownList = base0_0066_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0066_leaf : List (Row 10 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 3 4), 1), (.pos (.paircap 5 6), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleInnerFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {2, 3} [0, 3, 4, 8]), 1),
    (.pos (.innerFloor {2, 3} [0, 3, 4, 8]), 1), (.pos (.impossibleFloor {4, 5} [0, 5, 6, 9]), 1), (.pos (.innerFloor {4, 5} [0, 5, 6, 9]), 1),
    (.pos (.impossibleFloor {0, 1, 2, 3} [0, 1, 2, 3, 4, 7, 8]), 1), (.pos (.impossibleFloor {0, 1, 4, 5} [0, 1, 2, 5, 6, 7, 9]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 2), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0066_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [281], [], [609], [], [], [], [], []]

/-- The masks are those of the entries. -/
theorem base0_0066_leafM_ok : base0_0066_leafM = base0_0066_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base0_0066_plainE : base0_0066.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0066_inj : Function.Injective base0_0066.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0066_ok : Leaf.okPart base0_0066 [] base0_0066_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0066_chunk0 : Leaf.unkPartM base0_0066_leaf base0_0066_leafM (List.take 32 base0_0066_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0066_chunk1 : Leaf.unkPartM base0_0066_leaf base0_0066_leafM (List.take 32 (List.drop 32 base0_0066_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0066_chunk2 : Leaf.unkPartM base0_0066_leaf base0_0066_leafM (List.take 32 (List.drop 64 base0_0066_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0066_rest : Leaf.restPart base0_0066 base0_0066_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0066_checked : Leaf.check base0_0066 [] base0_0066_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0066) (ok := base0_0066_leaf) (chunks := [(List.take 32 base0_0066_U), (List.take 32 (List.drop 32 base0_0066_U)), (List.take 32 (List.drop 64 base0_0066_U))]) base0_0066_ok rfl ?_ base0_0066_leafM_ok ?_ base0_0066_rest
  · rw [base0_0066_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0066_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0066_chunk1
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0066_chunk2

/-- The labels, the sizes of their classes and the ordered edge total of
representative 67. A private group may be empty. -/
def base0_0067 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 3}, {2, 4}, {3, 5}, {4, 5}],
   [8, 4, 4, 2, 2, 2, 2, 2, 3, 1, 1, 3], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0067_nz : NeZero base0_0067.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0067_U : List (Fin base0_0067.n × Fin base0_0067.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((1 : Fin 12), (11 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (8 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((2 : Fin 12), (11 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (11 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (9 : Fin 12)), ((4 : Fin 12), (11 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (10 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (8 : Fin 12)), ((6 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (10 : Fin 12)), ((7 : Fin 12), (11 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (2 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (6 : Fin 12)), ((8 : Fin 12), (7 : Fin 12)), ((8 : Fin 12), (11 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (4 : Fin 12)), ((9 : Fin 12), (6 : Fin 12)), ((9 : Fin 12), (7 : Fin 12)), ((9 : Fin 12), (10 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (5 : Fin 12)), ((10 : Fin 12), (7 : Fin 12)), ((10 : Fin 12), (9 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (1 : Fin 12)), ((11 : Fin 12), (2 : Fin 12)), ((11 : Fin 12), (3 : Fin 12)), ((11 : Fin 12), (4 : Fin 12)), ((11 : Fin 12), (7 : Fin 12)), ((11 : Fin 12), (8 : Fin 12))]

theorem base0_0067_unknowns : base0_0067.unknownList = base0_0067_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0067_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 3 4), 1), (.pos (.paircap 5 6), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleInnerFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.floor {2, 3} [0, 3, 4, 8]), 1),
    (.pos (.floor {4, 5} [0, 5, 6, 11]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 2), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0067_leafM : List (List ℕ) :=
  [[], [], [], [], [], [281], [2145], [], [], []]

/-- The masks are those of the entries. -/
theorem base0_0067_leafM_ok : base0_0067_leafM = base0_0067_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base0_0067_plainE : base0_0067.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0067_inj : Function.Injective base0_0067.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0067_ok : Leaf.okPart base0_0067 [] base0_0067_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0067_chunk0 : Leaf.unkPartM base0_0067_leaf base0_0067_leafM (List.take 32 base0_0067_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0067_chunk1 : Leaf.unkPartM base0_0067_leaf base0_0067_leafM (List.take 32 (List.drop 32 base0_0067_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0067_chunk2 : Leaf.unkPartM base0_0067_leaf base0_0067_leafM (List.take 32 (List.drop 64 base0_0067_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0067_chunk3 : Leaf.unkPartM base0_0067_leaf base0_0067_leafM (List.take 32 (List.drop 96 base0_0067_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0067_rest : Leaf.restPart base0_0067 base0_0067_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0067_checked : Leaf.check base0_0067 [] base0_0067_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0067) (ok := base0_0067_leaf) (chunks := [(List.take 32 base0_0067_U), (List.take 32 (List.drop 32 base0_0067_U)), (List.take 32 (List.drop 64 base0_0067_U)), (List.take 32 (List.drop 96 base0_0067_U))]) base0_0067_ok rfl ?_ base0_0067_leafM_ok ?_ base0_0067_rest
  · rw [base0_0067_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0067_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0067_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0067_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0067_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 68. A private group may be empty. -/
def base0_0068 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 3}, {3, 5}, {4, 5}],
   [8, 4, 4, 3, 2, 2, 1, 2, 3, 1, 4], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0068_nz : NeZero base0_0068.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0068_U : List (Fin base0_0068.n × Fin base0_0068.n) :=
  [((0 : Fin 11), (0 : Fin 11)), ((0 : Fin 11), (1 : Fin 11)), ((0 : Fin 11), (2 : Fin 11)), ((0 : Fin 11), (3 : Fin 11)), ((0 : Fin 11), (4 : Fin 11)), ((0 : Fin 11), (5 : Fin 11)), ((0 : Fin 11), (6 : Fin 11)), ((0 : Fin 11), (7 : Fin 11)), ((0 : Fin 11), (8 : Fin 11)), ((0 : Fin 11), (9 : Fin 11)), ((0 : Fin 11), (10 : Fin 11)), ((1 : Fin 11), (0 : Fin 11)), ((1 : Fin 11), (2 : Fin 11)), ((1 : Fin 11), (3 : Fin 11)), ((1 : Fin 11), (4 : Fin 11)), ((1 : Fin 11), (5 : Fin 11)), ((1 : Fin 11), (6 : Fin 11)), ((1 : Fin 11), (8 : Fin 11)), ((1 : Fin 11), (9 : Fin 11)), ((1 : Fin 11), (10 : Fin 11)), ((2 : Fin 11), (0 : Fin 11)), ((2 : Fin 11), (1 : Fin 11)), ((2 : Fin 11), (3 : Fin 11)), ((2 : Fin 11), (4 : Fin 11)), ((2 : Fin 11), (5 : Fin 11)), ((2 : Fin 11), (6 : Fin 11)), ((2 : Fin 11), (8 : Fin 11)), ((2 : Fin 11), (9 : Fin 11)), ((2 : Fin 11), (10 : Fin 11)), ((3 : Fin 11), (0 : Fin 11)), ((3 : Fin 11), (1 : Fin 11)), ((3 : Fin 11), (2 : Fin 11)), ((3 : Fin 11), (4 : Fin 11)), ((3 : Fin 11), (5 : Fin 11)), ((3 : Fin 11), (6 : Fin 11)), ((3 : Fin 11), (7 : Fin 11)), ((3 : Fin 11), (9 : Fin 11)), ((3 : Fin 11), (10 : Fin 11)), ((4 : Fin 11), (0 : Fin 11)), ((4 : Fin 11), (1 : Fin 11)), ((4 : Fin 11), (2 : Fin 11)), ((4 : Fin 11), (3 : Fin 11)), ((4 : Fin 11), (5 : Fin 11)), ((4 : Fin 11), (6 : Fin 11)), ((4 : Fin 11), (7 : Fin 11)), ((4 : Fin 11), (10 : Fin 11)), ((5 : Fin 11), (0 : Fin 11)), ((5 : Fin 11), (1 : Fin 11)), ((5 : Fin 11), (2 : Fin 11)), ((5 : Fin 11), (3 : Fin 11)), ((5 : Fin 11), (4 : Fin 11)), ((5 : Fin 11), (6 : Fin 11)), ((5 : Fin 11), (7 : Fin 11)), ((5 : Fin 11), (8 : Fin 11)), ((5 : Fin 11), (9 : Fin 11)), ((6 : Fin 11), (0 : Fin 11)), ((6 : Fin 11), (1 : Fin 11)), ((6 : Fin 11), (2 : Fin 11)), ((6 : Fin 11), (3 : Fin 11)), ((6 : Fin 11), (4 : Fin 11)), ((6 : Fin 11), (5 : Fin 11)), ((6 : Fin 11), (7 : Fin 11)), ((6 : Fin 11), (8 : Fin 11)), ((7 : Fin 11), (0 : Fin 11)), ((7 : Fin 11), (3 : Fin 11)), ((7 : Fin 11), (4 : Fin 11)), ((7 : Fin 11), (5 : Fin 11)), ((7 : Fin 11), (6 : Fin 11)), ((7 : Fin 11), (8 : Fin 11)), ((7 : Fin 11), (9 : Fin 11)), ((7 : Fin 11), (10 : Fin 11)), ((8 : Fin 11), (0 : Fin 11)), ((8 : Fin 11), (1 : Fin 11)), ((8 : Fin 11), (2 : Fin 11)), ((8 : Fin 11), (5 : Fin 11)), ((8 : Fin 11), (6 : Fin 11)), ((8 : Fin 11), (7 : Fin 11)), ((8 : Fin 11), (10 : Fin 11)), ((9 : Fin 11), (0 : Fin 11)), ((9 : Fin 11), (1 : Fin 11)), ((9 : Fin 11), (2 : Fin 11)), ((9 : Fin 11), (3 : Fin 11)), ((9 : Fin 11), (5 : Fin 11)), ((9 : Fin 11), (7 : Fin 11)), ((10 : Fin 11), (0 : Fin 11)), ((10 : Fin 11), (1 : Fin 11)), ((10 : Fin 11), (2 : Fin 11)), ((10 : Fin 11), (3 : Fin 11)), ((10 : Fin 11), (4 : Fin 11)), ((10 : Fin 11), (7 : Fin 11)), ((10 : Fin 11), (8 : Fin 11))]

theorem base0_0068_unknowns : base0_0068.unknownList = base0_0068_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0068_leaf : List (Row 11 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 3 4), 1), (.pos (.paircap 5 6), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleInnerFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {2, 3} [0, 3, 4, 8]), 1),
    (.pos (.innerFloor {2, 3} [0, 3, 4, 8]), 1), (.pos (.floor {4, 5} [0, 5, 6, 10]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 1),
    (.pos (.impossibleFloor {0, 1, 2, 3} [0, 1, 2, 3, 4, 7, 8]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 2), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0068_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [281], [1121], [], [], [], [], []]

/-- The masks are those of the entries. -/
theorem base0_0068_leafM_ok : base0_0068_leafM = base0_0068_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base0_0068_plainE : base0_0068.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0068_inj : Function.Injective base0_0068.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0068_ok : Leaf.okPart base0_0068 [] base0_0068_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0068_chunk0 : Leaf.unkPartM base0_0068_leaf base0_0068_leafM (List.take 32 base0_0068_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0068_chunk1 : Leaf.unkPartM base0_0068_leaf base0_0068_leafM (List.take 32 (List.drop 32 base0_0068_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0068_chunk2 : Leaf.unkPartM base0_0068_leaf base0_0068_leafM (List.take 32 (List.drop 64 base0_0068_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0068_rest : Leaf.restPart base0_0068 base0_0068_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0068_checked : Leaf.check base0_0068 [] base0_0068_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0068) (ok := base0_0068_leaf) (chunks := [(List.take 32 base0_0068_U), (List.take 32 (List.drop 32 base0_0068_U)), (List.take 32 (List.drop 64 base0_0068_U))]) base0_0068_ok rfl ?_ base0_0068_leafM_ok ?_ base0_0068_rest
  · rw [base0_0068_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0068_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0068_chunk1
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0068_chunk2

/-- The labels, the sizes of their classes and the ordered edge total of
representative 69. A private group may be empty. -/
def base0_0069 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 3}, {4, 5}],
   [8, 4, 4, 3, 3, 1, 1, 2, 3, 5], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0069_nz : NeZero base0_0069.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0069_U : List (Fin base0_0069.n × Fin base0_0069.n) :=
  [((0 : Fin 10), (0 : Fin 10)), ((0 : Fin 10), (1 : Fin 10)), ((0 : Fin 10), (2 : Fin 10)), ((0 : Fin 10), (3 : Fin 10)), ((0 : Fin 10), (4 : Fin 10)), ((0 : Fin 10), (5 : Fin 10)), ((0 : Fin 10), (6 : Fin 10)), ((0 : Fin 10), (7 : Fin 10)), ((0 : Fin 10), (8 : Fin 10)), ((0 : Fin 10), (9 : Fin 10)), ((1 : Fin 10), (0 : Fin 10)), ((1 : Fin 10), (2 : Fin 10)), ((1 : Fin 10), (3 : Fin 10)), ((1 : Fin 10), (4 : Fin 10)), ((1 : Fin 10), (5 : Fin 10)), ((1 : Fin 10), (6 : Fin 10)), ((1 : Fin 10), (8 : Fin 10)), ((1 : Fin 10), (9 : Fin 10)), ((2 : Fin 10), (0 : Fin 10)), ((2 : Fin 10), (1 : Fin 10)), ((2 : Fin 10), (3 : Fin 10)), ((2 : Fin 10), (4 : Fin 10)), ((2 : Fin 10), (5 : Fin 10)), ((2 : Fin 10), (6 : Fin 10)), ((2 : Fin 10), (8 : Fin 10)), ((2 : Fin 10), (9 : Fin 10)), ((3 : Fin 10), (0 : Fin 10)), ((3 : Fin 10), (1 : Fin 10)), ((3 : Fin 10), (2 : Fin 10)), ((3 : Fin 10), (4 : Fin 10)), ((3 : Fin 10), (5 : Fin 10)), ((3 : Fin 10), (6 : Fin 10)), ((3 : Fin 10), (7 : Fin 10)), ((3 : Fin 10), (9 : Fin 10)), ((4 : Fin 10), (0 : Fin 10)), ((4 : Fin 10), (1 : Fin 10)), ((4 : Fin 10), (2 : Fin 10)), ((4 : Fin 10), (3 : Fin 10)), ((4 : Fin 10), (5 : Fin 10)), ((4 : Fin 10), (6 : Fin 10)), ((4 : Fin 10), (7 : Fin 10)), ((4 : Fin 10), (9 : Fin 10)), ((5 : Fin 10), (0 : Fin 10)), ((5 : Fin 10), (1 : Fin 10)), ((5 : Fin 10), (2 : Fin 10)), ((5 : Fin 10), (3 : Fin 10)), ((5 : Fin 10), (4 : Fin 10)), ((5 : Fin 10), (6 : Fin 10)), ((5 : Fin 10), (7 : Fin 10)), ((5 : Fin 10), (8 : Fin 10)), ((6 : Fin 10), (0 : Fin 10)), ((6 : Fin 10), (1 : Fin 10)), ((6 : Fin 10), (2 : Fin 10)), ((6 : Fin 10), (3 : Fin 10)), ((6 : Fin 10), (4 : Fin 10)), ((6 : Fin 10), (5 : Fin 10)), ((6 : Fin 10), (7 : Fin 10)), ((6 : Fin 10), (8 : Fin 10)), ((7 : Fin 10), (0 : Fin 10)), ((7 : Fin 10), (3 : Fin 10)), ((7 : Fin 10), (4 : Fin 10)), ((7 : Fin 10), (5 : Fin 10)), ((7 : Fin 10), (6 : Fin 10)), ((7 : Fin 10), (8 : Fin 10)), ((7 : Fin 10), (9 : Fin 10)), ((8 : Fin 10), (0 : Fin 10)), ((8 : Fin 10), (1 : Fin 10)), ((8 : Fin 10), (2 : Fin 10)), ((8 : Fin 10), (5 : Fin 10)), ((8 : Fin 10), (6 : Fin 10)), ((8 : Fin 10), (7 : Fin 10)), ((8 : Fin 10), (9 : Fin 10)), ((9 : Fin 10), (0 : Fin 10)), ((9 : Fin 10), (1 : Fin 10)), ((9 : Fin 10), (2 : Fin 10)), ((9 : Fin 10), (3 : Fin 10)), ((9 : Fin 10), (4 : Fin 10)), ((9 : Fin 10), (7 : Fin 10)), ((9 : Fin 10), (8 : Fin 10))]

theorem base0_0069_unknowns : base0_0069.unknownList = base0_0069_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0069_leaf : List (Row 10 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 3 4), 1), (.pos (.paircap 5 6), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleInnerFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {2, 3} [0, 3, 4, 8]), 1),
    (.pos (.innerFloor {2, 3} [0, 3, 4, 8]), 1), (.pos (.floor {4, 5} [0, 5, 6, 9]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 1),
    (.pos (.impossibleFloor {0, 1, 3} [0, 1, 2, 4, 7]), 1), (.pos (.impossibleFloor {0, 2, 3} [0, 1, 3, 4, 8]), 1), (.pos (.impossibleFloor {1, 2, 3} [0, 2, 3, 4, 8]), 1),
    (.pos (.impossibleFloor {0, 1, 2, 3} [0, 1, 2, 3, 4, 7, 8]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 2), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0069_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [281], [609], [], [], [], [], [], [], [], []]

/-- The masks are those of the entries. -/
theorem base0_0069_leafM_ok : base0_0069_leafM = base0_0069_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base0_0069_plainE : base0_0069.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0069_inj : Function.Injective base0_0069.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0069_ok : Leaf.okPart base0_0069 [] base0_0069_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0069_chunk0 : Leaf.unkPartM base0_0069_leaf base0_0069_leafM (List.take 32 base0_0069_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0069_chunk1 : Leaf.unkPartM base0_0069_leaf base0_0069_leafM (List.take 32 (List.drop 32 base0_0069_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0069_chunk2 : Leaf.unkPartM base0_0069_leaf base0_0069_leafM (List.take 32 (List.drop 64 base0_0069_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0069_rest : Leaf.restPart base0_0069 base0_0069_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0069_checked : Leaf.check base0_0069 [] base0_0069_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0069) (ok := base0_0069_leaf) (chunks := [(List.take 32 base0_0069_U), (List.take 32 (List.drop 32 base0_0069_U)), (List.take 32 (List.drop 64 base0_0069_U))]) base0_0069_ok rfl ?_ base0_0069_leafM_ok ?_ base0_0069_rest
  · rw [base0_0069_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0069_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0069_chunk1
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0069_chunk2

/-- The labels, the sizes of their classes and the ordered edge total of
representative 70. A private group may be empty. -/
def base0_0070 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 3}, {2, 4}, {3, 5}, {4, 5}],
   [8, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0070_nz : NeZero base0_0070.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0070_U : List (Fin base0_0070.n × Fin base0_0070.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((1 : Fin 12), (11 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (8 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((2 : Fin 12), (11 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (11 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (9 : Fin 12)), ((4 : Fin 12), (11 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (10 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (8 : Fin 12)), ((6 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (10 : Fin 12)), ((7 : Fin 12), (11 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (2 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (6 : Fin 12)), ((8 : Fin 12), (7 : Fin 12)), ((8 : Fin 12), (11 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (4 : Fin 12)), ((9 : Fin 12), (6 : Fin 12)), ((9 : Fin 12), (7 : Fin 12)), ((9 : Fin 12), (10 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (5 : Fin 12)), ((10 : Fin 12), (7 : Fin 12)), ((10 : Fin 12), (9 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (1 : Fin 12)), ((11 : Fin 12), (2 : Fin 12)), ((11 : Fin 12), (3 : Fin 12)), ((11 : Fin 12), (4 : Fin 12)), ((11 : Fin 12), (7 : Fin 12)), ((11 : Fin 12), (8 : Fin 12))]

theorem base0_0070_unknowns : base0_0070.unknownList = base0_0070_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0070_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 4), 1), (.pos (.cap 5), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleInnerFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 8, 9]), 1),
    (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 10, 11]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.pair 1 4 (none : Option (Fin 12))), 1), (.pos (.pair 1 5 (none : Option (Fin 12))), 1),
    (.pos (.sees 4 1 [2, 7]), 1), (.pos (.sees 5 1 [2, 7]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0070_leafM : List (List ℕ) :=
  [[], [], [], [], [], [825], [3185], [], [], [], [], [], [132], [132]]

/-- The masks are those of the entries. -/
theorem base0_0070_leafM_ok : base0_0070_leafM = base0_0070_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base0_0070_plainE : base0_0070.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0070_inj : Function.Injective base0_0070.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0070_ok : Leaf.okPart base0_0070 [] base0_0070_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0070_chunk0 : Leaf.unkPartM base0_0070_leaf base0_0070_leafM (List.take 32 base0_0070_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0070_chunk1 : Leaf.unkPartM base0_0070_leaf base0_0070_leafM (List.take 32 (List.drop 32 base0_0070_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0070_chunk2 : Leaf.unkPartM base0_0070_leaf base0_0070_leafM (List.take 32 (List.drop 64 base0_0070_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0070_chunk3 : Leaf.unkPartM base0_0070_leaf base0_0070_leafM (List.take 32 (List.drop 96 base0_0070_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0070_rest : Leaf.restPart base0_0070 base0_0070_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0070_checked : Leaf.check base0_0070 [] base0_0070_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0070) (ok := base0_0070_leaf) (chunks := [(List.take 32 base0_0070_U), (List.take 32 (List.drop 32 base0_0070_U)), (List.take 32 (List.drop 64 base0_0070_U)), (List.take 32 (List.drop 96 base0_0070_U))]) base0_0070_ok rfl ?_ base0_0070_leafM_ok ?_ base0_0070_rest
  · rw [base0_0070_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0070_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0070_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0070_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0070_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 71. A private group may be empty. -/
def base0_0071 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 3}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0071_nz : NeZero base0_0071.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0071_U : List (Fin base0_0071.n × Fin base0_0071.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base0_0071_unknowns : base0_0071.unknownList = base0_0071_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0071_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 3), 1), (.pos (.cap 4), 1),
    (.pos (.cap 5), 1), (.pos (.cap 6), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2),
    (.pos (.impossibleInnerFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 8, 9, 11]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 8, 10, 12]), 1),
    (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 9, 10, 13]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 11, 12, 13]), 1), (.pos (.contact 0 1), 2),
    (.pos (.contact 0 2), 2), (.pos (.nosilent 0 7 1 2), 2), (.pos (.pair 1 3 (none : Option (Fin 14))), 1),
    (.pos (.pair 1 4 (none : Option (Fin 14))), 1), (.pos (.pair 2 5 (none : Option (Fin 14))), 1), (.pos (.pair 2 6 (none : Option (Fin 14))), 1),
    (.pos (.sees 3 1 [2, 7]), 1), (.pos (.sees 4 1 [2, 7]), 1), (.pos (.sees 5 0 [1, 7]), 1),
    (.pos (.sees 6 0 [1, 7]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0071_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [2873], [5465], [9833], [14449], [], [], [], [], [], [], [], [132], [132], [130], [130]]

/-- The masks are those of the entries. -/
theorem base0_0071_leafM_ok : base0_0071_leafM = base0_0071_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base0_0071_plainE : base0_0071.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0071_inj : Function.Injective base0_0071.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0071_ok : Leaf.okPart base0_0071 [] base0_0071_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0071_chunk0 : Leaf.unkPartM base0_0071_leaf base0_0071_leafM (List.take 32 base0_0071_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0071_chunk1 : Leaf.unkPartM base0_0071_leaf base0_0071_leafM (List.take 32 (List.drop 32 base0_0071_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0071_chunk2 : Leaf.unkPartM base0_0071_leaf base0_0071_leafM (List.take 32 (List.drop 64 base0_0071_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0071_chunk3 : Leaf.unkPartM base0_0071_leaf base0_0071_leafM (List.take 32 (List.drop 96 base0_0071_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0071_chunk4 : Leaf.unkPartM base0_0071_leaf base0_0071_leafM (List.take 32 (List.drop 128 base0_0071_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0071_rest : Leaf.restPart base0_0071 base0_0071_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0071_checked : Leaf.check base0_0071 [] base0_0071_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0071) (ok := base0_0071_leaf) (chunks := [(List.take 32 base0_0071_U), (List.take 32 (List.drop 32 base0_0071_U)), (List.take 32 (List.drop 64 base0_0071_U)), (List.take 32 (List.drop 96 base0_0071_U)), (List.take 32 (List.drop 128 base0_0071_U))]) base0_0071_ok rfl ?_ base0_0071_leafM_ok ?_ base0_0071_rest
  · rw [base0_0071_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0071_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0071_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0071_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0071_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0071_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 72. A private group may be empty. -/
def base0_0072 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 3}, {2, 4}, {3, 5}, {4, 5}],
   [8, 4, 4, 3, 2, 2, 1, 2, 2, 1, 2, 3], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0072_nz : NeZero base0_0072.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0072_U : List (Fin base0_0072.n × Fin base0_0072.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((1 : Fin 12), (11 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (8 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((2 : Fin 12), (11 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (11 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (9 : Fin 12)), ((4 : Fin 12), (11 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (10 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (8 : Fin 12)), ((6 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (10 : Fin 12)), ((7 : Fin 12), (11 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (2 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (6 : Fin 12)), ((8 : Fin 12), (7 : Fin 12)), ((8 : Fin 12), (11 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (4 : Fin 12)), ((9 : Fin 12), (6 : Fin 12)), ((9 : Fin 12), (7 : Fin 12)), ((9 : Fin 12), (10 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (5 : Fin 12)), ((10 : Fin 12), (7 : Fin 12)), ((10 : Fin 12), (9 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (1 : Fin 12)), ((11 : Fin 12), (2 : Fin 12)), ((11 : Fin 12), (3 : Fin 12)), ((11 : Fin 12), (4 : Fin 12)), ((11 : Fin 12), (7 : Fin 12)), ((11 : Fin 12), (8 : Fin 12))]

theorem base0_0072_unknowns : base0_0072.unknownList = base0_0072_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0072_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 3), 1), (.pos (.paircap 5 6), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.impossibleInnerFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {0, 2} [0, 1, 3]), 1),
    (.pos (.floor {2, 3} [0, 3, 4, 8]), 1), (.pos (.floor {2, 4} [0, 3, 5, 9]), 1), (.pos (.floor {4, 5} [0, 5, 6, 11]), 1),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 2), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 2),
    (.pos (.nosilent 0 7 1 2), 2), (.pos (.sees 0 3 [4, 8, 10]), 1), (.pos (.sees 0 5 [6, 10, 11]), 1),
    (.pos (.sees 3 1 [2, 7]), 1), (.pos (.sees 3 5 [6, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0072_leafM : List (List ℕ) :=
  [[], [], [], [], [], [11], [281], [553], [2145], [], [], [], [], [1296], [3136], [132], [3136]]

/-- The masks are those of the entries. -/
theorem base0_0072_leafM_ok : base0_0072_leafM = base0_0072_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base0_0072_plainE : base0_0072.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0072_inj : Function.Injective base0_0072.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0072_ok : Leaf.okPart base0_0072 [] base0_0072_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0072_chunk0 : Leaf.unkPartM base0_0072_leaf base0_0072_leafM (List.take 32 base0_0072_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0072_chunk1 : Leaf.unkPartM base0_0072_leaf base0_0072_leafM (List.take 32 (List.drop 32 base0_0072_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0072_chunk2 : Leaf.unkPartM base0_0072_leaf base0_0072_leafM (List.take 32 (List.drop 64 base0_0072_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0072_chunk3 : Leaf.unkPartM base0_0072_leaf base0_0072_leafM (List.take 32 (List.drop 96 base0_0072_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0072_rest : Leaf.restPart base0_0072 base0_0072_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0072_checked : Leaf.check base0_0072 [] base0_0072_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0072) (ok := base0_0072_leaf) (chunks := [(List.take 32 base0_0072_U), (List.take 32 (List.drop 32 base0_0072_U)), (List.take 32 (List.drop 64 base0_0072_U)), (List.take 32 (List.drop 96 base0_0072_U))]) base0_0072_ok rfl ?_ base0_0072_leafM_ok ?_ base0_0072_rest
  · rw [base0_0072_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0072_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0072_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0072_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0072_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 73. A private group may be empty. -/
def base0_0073 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 3}, {2, 4}, {3, 5}, {4, 5}],
   [8, 4, 4, 3, 3, 1, 1, 2, 2, 1, 1, 4], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0073_nz : NeZero base0_0073.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0073_U : List (Fin base0_0073.n × Fin base0_0073.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((1 : Fin 12), (11 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (8 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((2 : Fin 12), (11 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (11 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (9 : Fin 12)), ((4 : Fin 12), (11 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (10 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (8 : Fin 12)), ((6 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (10 : Fin 12)), ((7 : Fin 12), (11 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (2 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (6 : Fin 12)), ((8 : Fin 12), (7 : Fin 12)), ((8 : Fin 12), (11 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (4 : Fin 12)), ((9 : Fin 12), (6 : Fin 12)), ((9 : Fin 12), (7 : Fin 12)), ((9 : Fin 12), (10 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (5 : Fin 12)), ((10 : Fin 12), (7 : Fin 12)), ((10 : Fin 12), (9 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (1 : Fin 12)), ((11 : Fin 12), (2 : Fin 12)), ((11 : Fin 12), (3 : Fin 12)), ((11 : Fin 12), (4 : Fin 12)), ((11 : Fin 12), (7 : Fin 12)), ((11 : Fin 12), (8 : Fin 12))]

theorem base0_0073_unknowns : base0_0073.unknownList = base0_0073_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0073_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 3), 2), (.pos (.cap 4), 1),
    (.pos (.cap 8), 1), (.pos (.paircap 5 6), 2), (.pos (.paircap 5 10), 1),
    (.pos (.paircap 6 9), 2), (.pos (.paircap 7 10), 1), (.pos (.paircap 9 10), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.impossibleInnerFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.impossibleFloor {2, 3} [0, 3, 4, 8]), 2),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 2), (.pos (.impossibleFloor {0, 1, 3} [0, 1, 2, 4, 7]), 2), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 8]), 1),
    (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 9, 11]), 1), (.pos (.impossibleFloor {0, 1, 2, 3} [0, 1, 2, 3, 4, 7, 8]), 2),
    (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 8, 9, 10, 11]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 2), 2), (.pos (.sees 3 0 [1, 7]), 1), (.pos (.sees 3 1 [2, 7]), 1),
    (.pos (.sees 7 3 [4, 8, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0073_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [283], [285], [2665], [], [3961], [], [], [], [130], [132], [1296]]

/-- The masks are those of the entries. -/
theorem base0_0073_leafM_ok : base0_0073_leafM = base0_0073_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base0_0073_plainE : base0_0073.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0073_inj : Function.Injective base0_0073.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0073_ok : Leaf.okPart base0_0073 [] base0_0073_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0073_chunk0 : Leaf.unkPartM base0_0073_leaf base0_0073_leafM (List.take 32 base0_0073_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0073_chunk1 : Leaf.unkPartM base0_0073_leaf base0_0073_leafM (List.take 32 (List.drop 32 base0_0073_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0073_chunk2 : Leaf.unkPartM base0_0073_leaf base0_0073_leafM (List.take 32 (List.drop 64 base0_0073_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0073_chunk3 : Leaf.unkPartM base0_0073_leaf base0_0073_leafM (List.take 32 (List.drop 96 base0_0073_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0073_rest : Leaf.restPart base0_0073 base0_0073_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0073_checked : Leaf.check base0_0073 [] base0_0073_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0073) (ok := base0_0073_leaf) (chunks := [(List.take 32 base0_0073_U), (List.take 32 (List.drop 32 base0_0073_U)), (List.take 32 (List.drop 64 base0_0073_U)), (List.take 32 (List.drop 96 base0_0073_U))]) base0_0073_ok rfl ?_ base0_0073_leafM_ok ?_ base0_0073_rest
  · rw [base0_0073_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0073_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0073_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0073_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0073_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 74. A private group may be empty. -/
def base0_0074 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 3}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 4, 3, 2, 2, 1, 2, 2, 1, 1, 1, 3], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0074_nz : NeZero base0_0074.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0074_U : List (Fin base0_0074.n × Fin base0_0074.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (8 : Fin 13))]

theorem base0_0074_unknowns : base0_0074.unknownList = base0_0074_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0074_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 5 6), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleInnerFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.floor {4, 5} [0, 5, 6, 12]), 1),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.sees 0 3 [4, 8, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0074_leafM : List (List ℕ) :=
  [[], [], [9], [], [], [4193], [], [], [], [], [3344]]

/-- The masks are those of the entries. -/
theorem base0_0074_leafM_ok : base0_0074_leafM = base0_0074_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base0_0074_plainE : base0_0074.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0074_inj : Function.Injective base0_0074.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0074_ok : Leaf.okPart base0_0074 [] base0_0074_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0074_chunk0 : Leaf.unkPartM base0_0074_leaf base0_0074_leafM (List.take 32 base0_0074_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0074_chunk1 : Leaf.unkPartM base0_0074_leaf base0_0074_leafM (List.take 32 (List.drop 32 base0_0074_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0074_chunk2 : Leaf.unkPartM base0_0074_leaf base0_0074_leafM (List.take 32 (List.drop 64 base0_0074_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0074_chunk3 : Leaf.unkPartM base0_0074_leaf base0_0074_leafM (List.take 32 (List.drop 96 base0_0074_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0074_rest : Leaf.restPart base0_0074 base0_0074_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0074_checked : Leaf.check base0_0074 [] base0_0074_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0074) (ok := base0_0074_leaf) (chunks := [(List.take 32 base0_0074_U), (List.take 32 (List.drop 32 base0_0074_U)), (List.take 32 (List.drop 64 base0_0074_U)), (List.take 32 (List.drop 96 base0_0074_U))]) base0_0074_ok rfl ?_ base0_0074_leafM_ok ?_ base0_0074_rest
  · rw [base0_0074_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0074_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0074_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0074_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0074_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 75. A private group may be empty. -/
def base0_0075 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 3}, {2, 5}, {3, 5}, {4, 5}],
   [8, 4, 4, 3, 3, 2, 0, 2, 2, 1, 1, 4], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0075_nz : NeZero base0_0075.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0075_U : List (Fin base0_0075.n × Fin base0_0075.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((1 : Fin 12), (11 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (8 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((2 : Fin 12), (11 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (11 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (9 : Fin 12)), ((4 : Fin 12), (11 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (9 : Fin 12)), ((5 : Fin 12), (10 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (10 : Fin 12)), ((7 : Fin 12), (11 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (2 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (6 : Fin 12)), ((8 : Fin 12), (7 : Fin 12)), ((8 : Fin 12), (11 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (4 : Fin 12)), ((9 : Fin 12), (5 : Fin 12)), ((9 : Fin 12), (7 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (5 : Fin 12)), ((10 : Fin 12), (7 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (1 : Fin 12)), ((11 : Fin 12), (2 : Fin 12)), ((11 : Fin 12), (3 : Fin 12)), ((11 : Fin 12), (4 : Fin 12)), ((11 : Fin 12), (7 : Fin 12)), ((11 : Fin 12), (8 : Fin 12))]

theorem base0_0075_unknowns : base0_0075.unknownList = base0_0075_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0075_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {2} [0, 3]), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleInnerFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {2, 3} [0, 3, 4, 8]), 1),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.impossibleFloor {0, 1, 3} [0, 1, 2, 4, 7]), 1), (.pos (.impossibleFloor {0, 1, 2, 3} [0, 1, 2, 3, 4, 7, 8]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 5), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 3 4), 1), (.pos (.sees 0 5 [6, 9, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0075_leafM : List (List ℕ) :=
  [[], [9], [17], [], [], [], [], [], [], [], [], [], [], [], [3648]]

/-- The masks are those of the entries. -/
theorem base0_0075_leafM_ok : base0_0075_leafM = base0_0075_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base0_0075_plainE : base0_0075.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0075_inj : Function.Injective base0_0075.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0075_ok : Leaf.okPart base0_0075 [] base0_0075_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0075_chunk0 : Leaf.unkPartM base0_0075_leaf base0_0075_leafM (List.take 32 base0_0075_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0075_chunk1 : Leaf.unkPartM base0_0075_leaf base0_0075_leafM (List.take 32 (List.drop 32 base0_0075_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0075_chunk2 : Leaf.unkPartM base0_0075_leaf base0_0075_leafM (List.take 32 (List.drop 64 base0_0075_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0075_chunk3 : Leaf.unkPartM base0_0075_leaf base0_0075_leafM (List.take 32 (List.drop 96 base0_0075_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0075_rest : Leaf.restPart base0_0075 base0_0075_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0075_checked : Leaf.check base0_0075 [] base0_0075_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0075) (ok := base0_0075_leaf) (chunks := [(List.take 32 base0_0075_U), (List.take 32 (List.drop 32 base0_0075_U)), (List.take 32 (List.drop 64 base0_0075_U)), (List.take 32 (List.drop 96 base0_0075_U))]) base0_0075_ok rfl ?_ base0_0075_leafM_ok ?_ base0_0075_rest
  · rw [base0_0075_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0075_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0075_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0075_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0075_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 76. A private group may be empty. -/
def base0_0076 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 3}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 4, 4, 2, 1, 1, 2, 2, 1, 1, 4], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0076_nz : NeZero base0_0076.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0076_U : List (Fin base0_0076.n × Fin base0_0076.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((1 : Fin 12), (11 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (8 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((2 : Fin 12), (11 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (9 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (11 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (11 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (10 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (8 : Fin 12)), ((6 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (10 : Fin 12)), ((7 : Fin 12), (11 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (2 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (6 : Fin 12)), ((8 : Fin 12), (7 : Fin 12)), ((8 : Fin 12), (11 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (3 : Fin 12)), ((9 : Fin 12), (6 : Fin 12)), ((9 : Fin 12), (7 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (5 : Fin 12)), ((10 : Fin 12), (7 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (1 : Fin 12)), ((11 : Fin 12), (2 : Fin 12)), ((11 : Fin 12), (3 : Fin 12)), ((11 : Fin 12), (4 : Fin 12)), ((11 : Fin 12), (7 : Fin 12)), ((11 : Fin 12), (8 : Fin 12))]

theorem base0_0076_unknowns : base0_0076.unknownList = base0_0076_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0076_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 5 6), 1), (.pos (.floor {1} [0, 2]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleInnerFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3]), 1),
    (.pos (.impossibleFloor {1, 2} [0, 2, 3]), 1), (.pos (.impossibleFloor {2, 3} [0, 3, 4, 8]), 1), (.pos (.floor {4, 5} [0, 5, 6, 11]), 1),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.impossibleFloor {0, 1, 2, 3} [0, 1, 2, 3, 4, 7, 8]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.sees 0 3 [4, 8, 9, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0076_leafM : List (List ℕ) :=
  [[], [], [5], [], [], [], [], [], [2145], [], [], [], [], [], [1808]]

/-- The masks are those of the entries. -/
theorem base0_0076_leafM_ok : base0_0076_leafM = base0_0076_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base0_0076_plainE : base0_0076.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0076_inj : Function.Injective base0_0076.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0076_ok : Leaf.okPart base0_0076 [] base0_0076_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0076_chunk0 : Leaf.unkPartM base0_0076_leaf base0_0076_leafM (List.take 32 base0_0076_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0076_chunk1 : Leaf.unkPartM base0_0076_leaf base0_0076_leafM (List.take 32 (List.drop 32 base0_0076_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0076_chunk2 : Leaf.unkPartM base0_0076_leaf base0_0076_leafM (List.take 32 (List.drop 64 base0_0076_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0076_chunk3 : Leaf.unkPartM base0_0076_leaf base0_0076_leafM (List.take 32 (List.drop 96 base0_0076_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0076_rest : Leaf.restPart base0_0076 base0_0076_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0076_checked : Leaf.check base0_0076 [] base0_0076_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0076) (ok := base0_0076_leaf) (chunks := [(List.take 32 base0_0076_U), (List.take 32 (List.drop 32 base0_0076_U)), (List.take 32 (List.drop 64 base0_0076_U)), (List.take 32 (List.drop 96 base0_0076_U))]) base0_0076_ok rfl ?_ base0_0076_leafM_ok ?_ base0_0076_rest
  · rw [base0_0076_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0076_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0076_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0076_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0076_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 77. A private group may be empty. -/
def base0_0077 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 3}, {3, 5}, {4, 5}],
   [8, 4, 4, 4, 2, 2, 0, 2, 2, 2, 4], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0077_nz : NeZero base0_0077.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0077_U : List (Fin base0_0077.n × Fin base0_0077.n) :=
  [((0 : Fin 11), (0 : Fin 11)), ((0 : Fin 11), (1 : Fin 11)), ((0 : Fin 11), (2 : Fin 11)), ((0 : Fin 11), (3 : Fin 11)), ((0 : Fin 11), (4 : Fin 11)), ((0 : Fin 11), (5 : Fin 11)), ((0 : Fin 11), (6 : Fin 11)), ((0 : Fin 11), (7 : Fin 11)), ((0 : Fin 11), (8 : Fin 11)), ((0 : Fin 11), (9 : Fin 11)), ((0 : Fin 11), (10 : Fin 11)), ((1 : Fin 11), (0 : Fin 11)), ((1 : Fin 11), (2 : Fin 11)), ((1 : Fin 11), (3 : Fin 11)), ((1 : Fin 11), (4 : Fin 11)), ((1 : Fin 11), (5 : Fin 11)), ((1 : Fin 11), (6 : Fin 11)), ((1 : Fin 11), (8 : Fin 11)), ((1 : Fin 11), (9 : Fin 11)), ((1 : Fin 11), (10 : Fin 11)), ((2 : Fin 11), (0 : Fin 11)), ((2 : Fin 11), (1 : Fin 11)), ((2 : Fin 11), (3 : Fin 11)), ((2 : Fin 11), (4 : Fin 11)), ((2 : Fin 11), (5 : Fin 11)), ((2 : Fin 11), (6 : Fin 11)), ((2 : Fin 11), (8 : Fin 11)), ((2 : Fin 11), (9 : Fin 11)), ((2 : Fin 11), (10 : Fin 11)), ((3 : Fin 11), (0 : Fin 11)), ((3 : Fin 11), (1 : Fin 11)), ((3 : Fin 11), (2 : Fin 11)), ((3 : Fin 11), (4 : Fin 11)), ((3 : Fin 11), (5 : Fin 11)), ((3 : Fin 11), (6 : Fin 11)), ((3 : Fin 11), (7 : Fin 11)), ((3 : Fin 11), (9 : Fin 11)), ((3 : Fin 11), (10 : Fin 11)), ((4 : Fin 11), (0 : Fin 11)), ((4 : Fin 11), (1 : Fin 11)), ((4 : Fin 11), (2 : Fin 11)), ((4 : Fin 11), (3 : Fin 11)), ((4 : Fin 11), (5 : Fin 11)), ((4 : Fin 11), (6 : Fin 11)), ((4 : Fin 11), (7 : Fin 11)), ((4 : Fin 11), (10 : Fin 11)), ((5 : Fin 11), (0 : Fin 11)), ((5 : Fin 11), (1 : Fin 11)), ((5 : Fin 11), (2 : Fin 11)), ((5 : Fin 11), (3 : Fin 11)), ((5 : Fin 11), (4 : Fin 11)), ((5 : Fin 11), (6 : Fin 11)), ((5 : Fin 11), (7 : Fin 11)), ((5 : Fin 11), (8 : Fin 11)), ((5 : Fin 11), (9 : Fin 11)), ((6 : Fin 11), (0 : Fin 11)), ((6 : Fin 11), (1 : Fin 11)), ((6 : Fin 11), (2 : Fin 11)), ((6 : Fin 11), (3 : Fin 11)), ((6 : Fin 11), (4 : Fin 11)), ((6 : Fin 11), (5 : Fin 11)), ((6 : Fin 11), (7 : Fin 11)), ((6 : Fin 11), (8 : Fin 11)), ((7 : Fin 11), (0 : Fin 11)), ((7 : Fin 11), (3 : Fin 11)), ((7 : Fin 11), (4 : Fin 11)), ((7 : Fin 11), (5 : Fin 11)), ((7 : Fin 11), (6 : Fin 11)), ((7 : Fin 11), (8 : Fin 11)), ((7 : Fin 11), (9 : Fin 11)), ((7 : Fin 11), (10 : Fin 11)), ((8 : Fin 11), (0 : Fin 11)), ((8 : Fin 11), (1 : Fin 11)), ((8 : Fin 11), (2 : Fin 11)), ((8 : Fin 11), (5 : Fin 11)), ((8 : Fin 11), (6 : Fin 11)), ((8 : Fin 11), (7 : Fin 11)), ((8 : Fin 11), (10 : Fin 11)), ((9 : Fin 11), (0 : Fin 11)), ((9 : Fin 11), (1 : Fin 11)), ((9 : Fin 11), (2 : Fin 11)), ((9 : Fin 11), (3 : Fin 11)), ((9 : Fin 11), (5 : Fin 11)), ((9 : Fin 11), (7 : Fin 11)), ((10 : Fin 11), (0 : Fin 11)), ((10 : Fin 11), (1 : Fin 11)), ((10 : Fin 11), (2 : Fin 11)), ((10 : Fin 11), (3 : Fin 11)), ((10 : Fin 11), (4 : Fin 11)), ((10 : Fin 11), (7 : Fin 11)), ((10 : Fin 11), (8 : Fin 11))]

theorem base0_0077_unknowns : base0_0077.unknownList = base0_0077_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0077_leaf : List (Row 11 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {1} [0, 2]), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1),
    (.pos (.impossibleInnerFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3]), 1), (.pos (.impossibleFloor {1, 2} [0, 2, 3]), 1),
    (.pos (.impossibleFloor {2, 3} [0, 3, 4, 8]), 1), (.pos (.floor {4, 5} [0, 5, 6, 10]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 1),
    (.pos (.impossibleFloor {0, 1, 2, 3} [0, 1, 2, 3, 4, 7, 8]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.sees 0 3 [4, 8, 9]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0077_leafM : List (List ℕ) :=
  [[], [5], [], [], [], [], [], [1121], [], [], [], [], [], [784]]

/-- The masks are those of the entries. -/
theorem base0_0077_leafM_ok : base0_0077_leafM = base0_0077_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base0_0077_plainE : base0_0077.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0077_inj : Function.Injective base0_0077.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0077_ok : Leaf.okPart base0_0077 [] base0_0077_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0077_chunk0 : Leaf.unkPartM base0_0077_leaf base0_0077_leafM (List.take 32 base0_0077_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0077_chunk1 : Leaf.unkPartM base0_0077_leaf base0_0077_leafM (List.take 32 (List.drop 32 base0_0077_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0077_chunk2 : Leaf.unkPartM base0_0077_leaf base0_0077_leafM (List.take 32 (List.drop 64 base0_0077_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0077_rest : Leaf.restPart base0_0077 base0_0077_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0077_checked : Leaf.check base0_0077 [] base0_0077_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0077) (ok := base0_0077_leaf) (chunks := [(List.take 32 base0_0077_U), (List.take 32 (List.drop 32 base0_0077_U)), (List.take 32 (List.drop 64 base0_0077_U))]) base0_0077_ok rfl ?_ base0_0077_leafM_ok ?_ base0_0077_rest
  · rw [base0_0077_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0077_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0077_chunk1
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0077_chunk2

/-- The labels, the sizes of their classes and the ordered edge total of
representative 78. A private group may be empty. -/
def base0_0078 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 3}, {3, 5}, {4, 5}],
   [8, 4, 4, 4, 3, 1, 0, 2, 2, 1, 5], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0078_nz : NeZero base0_0078.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0078_U : List (Fin base0_0078.n × Fin base0_0078.n) :=
  [((0 : Fin 11), (0 : Fin 11)), ((0 : Fin 11), (1 : Fin 11)), ((0 : Fin 11), (2 : Fin 11)), ((0 : Fin 11), (3 : Fin 11)), ((0 : Fin 11), (4 : Fin 11)), ((0 : Fin 11), (5 : Fin 11)), ((0 : Fin 11), (6 : Fin 11)), ((0 : Fin 11), (7 : Fin 11)), ((0 : Fin 11), (8 : Fin 11)), ((0 : Fin 11), (9 : Fin 11)), ((0 : Fin 11), (10 : Fin 11)), ((1 : Fin 11), (0 : Fin 11)), ((1 : Fin 11), (2 : Fin 11)), ((1 : Fin 11), (3 : Fin 11)), ((1 : Fin 11), (4 : Fin 11)), ((1 : Fin 11), (5 : Fin 11)), ((1 : Fin 11), (6 : Fin 11)), ((1 : Fin 11), (8 : Fin 11)), ((1 : Fin 11), (9 : Fin 11)), ((1 : Fin 11), (10 : Fin 11)), ((2 : Fin 11), (0 : Fin 11)), ((2 : Fin 11), (1 : Fin 11)), ((2 : Fin 11), (3 : Fin 11)), ((2 : Fin 11), (4 : Fin 11)), ((2 : Fin 11), (5 : Fin 11)), ((2 : Fin 11), (6 : Fin 11)), ((2 : Fin 11), (8 : Fin 11)), ((2 : Fin 11), (9 : Fin 11)), ((2 : Fin 11), (10 : Fin 11)), ((3 : Fin 11), (0 : Fin 11)), ((3 : Fin 11), (1 : Fin 11)), ((3 : Fin 11), (2 : Fin 11)), ((3 : Fin 11), (4 : Fin 11)), ((3 : Fin 11), (5 : Fin 11)), ((3 : Fin 11), (6 : Fin 11)), ((3 : Fin 11), (7 : Fin 11)), ((3 : Fin 11), (9 : Fin 11)), ((3 : Fin 11), (10 : Fin 11)), ((4 : Fin 11), (0 : Fin 11)), ((4 : Fin 11), (1 : Fin 11)), ((4 : Fin 11), (2 : Fin 11)), ((4 : Fin 11), (3 : Fin 11)), ((4 : Fin 11), (5 : Fin 11)), ((4 : Fin 11), (6 : Fin 11)), ((4 : Fin 11), (7 : Fin 11)), ((4 : Fin 11), (10 : Fin 11)), ((5 : Fin 11), (0 : Fin 11)), ((5 : Fin 11), (1 : Fin 11)), ((5 : Fin 11), (2 : Fin 11)), ((5 : Fin 11), (3 : Fin 11)), ((5 : Fin 11), (4 : Fin 11)), ((5 : Fin 11), (6 : Fin 11)), ((5 : Fin 11), (7 : Fin 11)), ((5 : Fin 11), (8 : Fin 11)), ((5 : Fin 11), (9 : Fin 11)), ((6 : Fin 11), (0 : Fin 11)), ((6 : Fin 11), (1 : Fin 11)), ((6 : Fin 11), (2 : Fin 11)), ((6 : Fin 11), (3 : Fin 11)), ((6 : Fin 11), (4 : Fin 11)), ((6 : Fin 11), (5 : Fin 11)), ((6 : Fin 11), (7 : Fin 11)), ((6 : Fin 11), (8 : Fin 11)), ((7 : Fin 11), (0 : Fin 11)), ((7 : Fin 11), (3 : Fin 11)), ((7 : Fin 11), (4 : Fin 11)), ((7 : Fin 11), (5 : Fin 11)), ((7 : Fin 11), (6 : Fin 11)), ((7 : Fin 11), (8 : Fin 11)), ((7 : Fin 11), (9 : Fin 11)), ((7 : Fin 11), (10 : Fin 11)), ((8 : Fin 11), (0 : Fin 11)), ((8 : Fin 11), (1 : Fin 11)), ((8 : Fin 11), (2 : Fin 11)), ((8 : Fin 11), (5 : Fin 11)), ((8 : Fin 11), (6 : Fin 11)), ((8 : Fin 11), (7 : Fin 11)), ((8 : Fin 11), (10 : Fin 11)), ((9 : Fin 11), (0 : Fin 11)), ((9 : Fin 11), (1 : Fin 11)), ((9 : Fin 11), (2 : Fin 11)), ((9 : Fin 11), (3 : Fin 11)), ((9 : Fin 11), (5 : Fin 11)), ((9 : Fin 11), (7 : Fin 11)), ((10 : Fin 11), (0 : Fin 11)), ((10 : Fin 11), (1 : Fin 11)), ((10 : Fin 11), (2 : Fin 11)), ((10 : Fin 11), (3 : Fin 11)), ((10 : Fin 11), (4 : Fin 11)), ((10 : Fin 11), (7 : Fin 11)), ((10 : Fin 11), (8 : Fin 11))]

theorem base0_0078_unknowns : base0_0078.unknownList = base0_0078_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0078_leaf : List (Row 11 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 4), 1), (.pos (.paircap 5 9), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.impossibleInnerFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.impossibleFloor {0, 2} [0, 1, 3]), 2),
    (.pos (.impossibleFloor {1, 2} [0, 2, 3]), 2), (.pos (.floor {1, 3} [0, 2, 4]), 1), (.pos (.impossibleFloor {2, 3} [0, 3, 4, 8]), 2),
    (.pos (.innerFloor {2, 3} [0, 3, 4, 8]), 1), (.pos (.floor {4, 5} [0, 5, 6, 10]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 2),
    (.pos (.impossibleFloor {0, 1, 3} [0, 1, 2, 4, 7]), 2), (.pos (.impossibleFloor {0, 2, 3} [0, 1, 3, 4, 8]), 2), (.pos (.impossibleFloor {1, 2, 3} [0, 2, 3, 4, 8]), 2),
    (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 9, 10]), 1), (.pos (.impossibleFloor {0, 1, 2, 3} [0, 1, 2, 3, 4, 7, 8]), 2), (.pos (.contact 0 1), 2),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 2), 2),
    (.pos (.nosilent 0 8 3 4), 1), (.pos (.sees 4 0 [1, 7]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0078_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [21], [], [281], [1121], [], [], [], [], [1649], [], [], [], [], [], [], [130]]

/-- The masks are those of the entries. -/
theorem base0_0078_leafM_ok : base0_0078_leafM = base0_0078_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base0_0078_plainE : base0_0078.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0078_inj : Function.Injective base0_0078.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0078_ok : Leaf.okPart base0_0078 [] base0_0078_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0078_chunk0 : Leaf.unkPartM base0_0078_leaf base0_0078_leafM (List.take 32 base0_0078_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0078_chunk1 : Leaf.unkPartM base0_0078_leaf base0_0078_leafM (List.take 32 (List.drop 32 base0_0078_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0078_chunk2 : Leaf.unkPartM base0_0078_leaf base0_0078_leafM (List.take 32 (List.drop 64 base0_0078_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0078_rest : Leaf.restPart base0_0078 base0_0078_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0078_checked : Leaf.check base0_0078 [] base0_0078_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0078) (ok := base0_0078_leaf) (chunks := [(List.take 32 base0_0078_U), (List.take 32 (List.drop 32 base0_0078_U)), (List.take 32 (List.drop 64 base0_0078_U))]) base0_0078_ok rfl ?_ base0_0078_leafM_ok ?_ base0_0078_rest
  · rw [base0_0078_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0078_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0078_chunk1
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0078_chunk2

/-- The labels, the sizes of their classes and the ordered edge total of
representative 79. A private group may be empty. -/
def base0_0079 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 3}, {4, 5}],
   [8, 4, 4, 4, 4, 0, 0, 2, 2, 6], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0079_nz : NeZero base0_0079.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0079_U : List (Fin base0_0079.n × Fin base0_0079.n) :=
  [((0 : Fin 10), (0 : Fin 10)), ((0 : Fin 10), (1 : Fin 10)), ((0 : Fin 10), (2 : Fin 10)), ((0 : Fin 10), (3 : Fin 10)), ((0 : Fin 10), (4 : Fin 10)), ((0 : Fin 10), (5 : Fin 10)), ((0 : Fin 10), (6 : Fin 10)), ((0 : Fin 10), (7 : Fin 10)), ((0 : Fin 10), (8 : Fin 10)), ((0 : Fin 10), (9 : Fin 10)), ((1 : Fin 10), (0 : Fin 10)), ((1 : Fin 10), (2 : Fin 10)), ((1 : Fin 10), (3 : Fin 10)), ((1 : Fin 10), (4 : Fin 10)), ((1 : Fin 10), (5 : Fin 10)), ((1 : Fin 10), (6 : Fin 10)), ((1 : Fin 10), (8 : Fin 10)), ((1 : Fin 10), (9 : Fin 10)), ((2 : Fin 10), (0 : Fin 10)), ((2 : Fin 10), (1 : Fin 10)), ((2 : Fin 10), (3 : Fin 10)), ((2 : Fin 10), (4 : Fin 10)), ((2 : Fin 10), (5 : Fin 10)), ((2 : Fin 10), (6 : Fin 10)), ((2 : Fin 10), (8 : Fin 10)), ((2 : Fin 10), (9 : Fin 10)), ((3 : Fin 10), (0 : Fin 10)), ((3 : Fin 10), (1 : Fin 10)), ((3 : Fin 10), (2 : Fin 10)), ((3 : Fin 10), (4 : Fin 10)), ((3 : Fin 10), (5 : Fin 10)), ((3 : Fin 10), (6 : Fin 10)), ((3 : Fin 10), (7 : Fin 10)), ((3 : Fin 10), (9 : Fin 10)), ((4 : Fin 10), (0 : Fin 10)), ((4 : Fin 10), (1 : Fin 10)), ((4 : Fin 10), (2 : Fin 10)), ((4 : Fin 10), (3 : Fin 10)), ((4 : Fin 10), (5 : Fin 10)), ((4 : Fin 10), (6 : Fin 10)), ((4 : Fin 10), (7 : Fin 10)), ((4 : Fin 10), (9 : Fin 10)), ((5 : Fin 10), (0 : Fin 10)), ((5 : Fin 10), (1 : Fin 10)), ((5 : Fin 10), (2 : Fin 10)), ((5 : Fin 10), (3 : Fin 10)), ((5 : Fin 10), (4 : Fin 10)), ((5 : Fin 10), (6 : Fin 10)), ((5 : Fin 10), (7 : Fin 10)), ((5 : Fin 10), (8 : Fin 10)), ((6 : Fin 10), (0 : Fin 10)), ((6 : Fin 10), (1 : Fin 10)), ((6 : Fin 10), (2 : Fin 10)), ((6 : Fin 10), (3 : Fin 10)), ((6 : Fin 10), (4 : Fin 10)), ((6 : Fin 10), (5 : Fin 10)), ((6 : Fin 10), (7 : Fin 10)), ((6 : Fin 10), (8 : Fin 10)), ((7 : Fin 10), (0 : Fin 10)), ((7 : Fin 10), (3 : Fin 10)), ((7 : Fin 10), (4 : Fin 10)), ((7 : Fin 10), (5 : Fin 10)), ((7 : Fin 10), (6 : Fin 10)), ((7 : Fin 10), (8 : Fin 10)), ((7 : Fin 10), (9 : Fin 10)), ((8 : Fin 10), (0 : Fin 10)), ((8 : Fin 10), (1 : Fin 10)), ((8 : Fin 10), (2 : Fin 10)), ((8 : Fin 10), (5 : Fin 10)), ((8 : Fin 10), (6 : Fin 10)), ((8 : Fin 10), (7 : Fin 10)), ((8 : Fin 10), (9 : Fin 10)), ((9 : Fin 10), (0 : Fin 10)), ((9 : Fin 10), (1 : Fin 10)), ((9 : Fin 10), (2 : Fin 10)), ((9 : Fin 10), (3 : Fin 10)), ((9 : Fin 10), (4 : Fin 10)), ((9 : Fin 10), (7 : Fin 10)), ((9 : Fin 10), (8 : Fin 10))]

theorem base0_0079_unknowns : base0_0079.unknownList = base0_0079_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0079_leaf : List (Row 10 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1),
    (.pos (.impossibleInnerFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3]), 1), (.pos (.impossibleFloor {0, 3} [0, 1, 4]), 1),
    (.pos (.impossibleFloor {1, 2} [0, 2, 3]), 1), (.pos (.impossibleFloor {1, 3} [0, 2, 4]), 1), (.pos (.impossibleFloor {2, 3} [0, 3, 4, 8]), 1),
    (.pos (.impossibleInnerFloor {2, 3} [0, 3, 4, 8]), 1), (.pos (.innerFloor {4, 5} [0, 5, 6, 9]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 1),
    (.pos (.impossibleFloor {0, 1, 3} [0, 1, 2, 4, 7]), 1), (.pos (.impossibleFloor {0, 2, 3} [0, 1, 3, 4, 8]), 1), (.pos (.impossibleFloor {1, 2, 3} [0, 2, 3, 4, 8]), 1),
    (.pos (.impossibleFloor {0, 1, 2, 3} [0, 1, 2, 3, 4, 7, 8]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 3 4), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0079_leafM : List (List ℕ) :=
  [[], [17], [], [], [], [], [], [], [], [], [609], [], [], [], [], [], [], [], [], [], []]

/-- The masks are those of the entries. -/
theorem base0_0079_leafM_ok : base0_0079_leafM = base0_0079_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base0_0079_plainE : base0_0079.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0079_inj : Function.Injective base0_0079.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0079_ok : Leaf.okPart base0_0079 [] base0_0079_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0079_chunk0 : Leaf.unkPartM base0_0079_leaf base0_0079_leafM (List.take 32 base0_0079_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0079_chunk1 : Leaf.unkPartM base0_0079_leaf base0_0079_leafM (List.take 32 (List.drop 32 base0_0079_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0079_chunk2 : Leaf.unkPartM base0_0079_leaf base0_0079_leafM (List.take 32 (List.drop 64 base0_0079_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0079_rest : Leaf.restPart base0_0079 base0_0079_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0079_checked : Leaf.check base0_0079 [] base0_0079_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0079) (ok := base0_0079_leaf) (chunks := [(List.take 32 base0_0079_U), (List.take 32 (List.drop 32 base0_0079_U)), (List.take 32 (List.drop 64 base0_0079_U))]) base0_0079_ok rfl ?_ base0_0079_leafM_ok ?_ base0_0079_rest
  · rw [base0_0079_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0079_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0079_chunk1
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0079_chunk2

end Erdos151
