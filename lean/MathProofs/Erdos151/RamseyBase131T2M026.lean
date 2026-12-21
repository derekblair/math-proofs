import MathProofs.Erdos151.RamseyClassFast

/-! Representatives 520 to 539 of the count triple (7, 19, 36) at 131 edges.
Every representative is a configuration with one leaf whose certificate the kernel
checks in parts: the entries, the unknowns in chunks (by the values of their positions and
the bit masks of their lists), and the remaining conditions. The unknowns are listed once;
the chunks are cuts of that list. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
representative 520. A private group may be empty. -/
def base2_0520 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {1, 4}, {2, 5}, {3, 5}, {4, 5}, {0, 2, 3}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0520_nz : NeZero base2_0520.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0520_U : List (Fin base2_0520.n × Fin base2_0520.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (13 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (12 : Fin 14))]

theorem base2_0520_unknowns : base2_0520.unknownList = base2_0520_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0520_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 3), 1), (.pos (.cap 4), 1),
    (.pos (.cap 5), 1), (.pos (.cap 6), 1), (.pos (.floor {2, 4} [0, 3, 5]), 1),
    (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7, 13]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 8, 9]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 11]), 1),
    (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 10, 12]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 11, 12]), 1), (.pos (.contact 0 1), 2),
    (.pos (.contact 0 2), 2), (.pos (.nosilent 0 7 1 3), 2), (.pos (.nosilent 0 8 2 4), 2),
    (.pos (.nosilent 0 9 2 5), 2), (.pos (.sees 0 5 [6, 10, 11, 12]), 1), (.pos (.sees 3 1 [2, 8, 9]), 1),
    (.pos (.sees 5 0 [1, 7, 13]), 1), (.pos (.sees 6 0 [1, 7, 13]), 1), (.pos (.sees 6 1 [2, 8, 9]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0520_leafM : List (List ℕ) :=
  [[], [], [], [], [], [41], [8347], [821], [3161], [5225], [6257], [], [], [], [], [], [7232], [772], [8322], [8322], [772]]

/-- The masks are those of the entries. -/
theorem base2_0520_leafM_ok : base2_0520_leafM = base2_0520_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base2_0520_plainE : base2_0520.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0520_inj : Function.Injective base2_0520.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0520_ok : Leaf.okPart base2_0520 [] base2_0520_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0520_chunk0 : Leaf.unkPartM base2_0520_leaf base2_0520_leafM (List.take 32 base2_0520_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0520_chunk1 : Leaf.unkPartM base2_0520_leaf base2_0520_leafM (List.take 32 (List.drop 32 base2_0520_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0520_chunk2 : Leaf.unkPartM base2_0520_leaf base2_0520_leafM (List.take 32 (List.drop 64 base2_0520_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0520_chunk3 : Leaf.unkPartM base2_0520_leaf base2_0520_leafM (List.take 32 (List.drop 96 base2_0520_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0520_chunk4 : Leaf.unkPartM base2_0520_leaf base2_0520_leafM (List.take 32 (List.drop 128 base2_0520_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0520_rest : Leaf.restPart base2_0520 base2_0520_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0520_checked : Leaf.check base2_0520 [] base2_0520_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0520) (ok := base2_0520_leaf) (chunks := [(List.take 32 base2_0520_U), (List.take 32 (List.drop 32 base2_0520_U)), (List.take 32 (List.drop 64 base2_0520_U)), (List.take 32 (List.drop 96 base2_0520_U)), (List.take 32 (List.drop 128 base2_0520_U))]) base2_0520_ok rfl ?_ base2_0520_leafM_ok ?_ base2_0520_rest
  · rw [base2_0520_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0520_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0520_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0520_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0520_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0520_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 521. A private group may be empty. -/
def base2_0521 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {1, 5}, {2, 3}, {4, 5}, {0, 2, 3}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0521_nz : NeZero base2_0521.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0521_U : List (Fin base2_0521.n × Fin base2_0521.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((11 : Fin 13), (12 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (6 : Fin 13)), ((12 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (11 : Fin 13))]

theorem base2_0521_unknowns : base2_0521.unknownList = base2_0521_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0521_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 5 6), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.floor {4, 5} [0, 5, 6, 11]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 8 2 4), 1), (.pos (.sees 0 2 [3, 7, 10, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0521_leafM : List (List ℕ) :=
  [[], [], [17], [2145], [], [], [], [5256]]

/-- The masks are those of the entries. -/
theorem base2_0521_leafM_ok : base2_0521_leafM = base2_0521_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base2_0521_plainE : base2_0521.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0521_inj : Function.Injective base2_0521.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0521_ok : Leaf.okPart base2_0521 [] base2_0521_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0521_chunk0 : Leaf.unkPartM base2_0521_leaf base2_0521_leafM (List.take 32 base2_0521_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0521_chunk1 : Leaf.unkPartM base2_0521_leaf base2_0521_leafM (List.take 32 (List.drop 32 base2_0521_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0521_chunk2 : Leaf.unkPartM base2_0521_leaf base2_0521_leafM (List.take 32 (List.drop 64 base2_0521_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0521_chunk3 : Leaf.unkPartM base2_0521_leaf base2_0521_leafM (List.take 32 (List.drop 96 base2_0521_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0521_rest : Leaf.restPart base2_0521 base2_0521_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0521_checked : Leaf.check base2_0521 [] base2_0521_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0521) (ok := base2_0521_leaf) (chunks := [(List.take 32 base2_0521_U), (List.take 32 (List.drop 32 base2_0521_U)), (List.take 32 (List.drop 64 base2_0521_U)), (List.take 32 (List.drop 96 base2_0521_U))]) base2_0521_ok rfl ?_ base2_0521_leafM_ok ?_ base2_0521_rest
  · rw [base2_0521_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0521_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0521_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0521_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0521_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 522. A private group may be empty. -/
def base2_0522 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {1, 5}, {2, 4}, {3, 5}, {4, 5}, {0, 2, 3}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0522_nz : NeZero base2_0522.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0522_U : List (Fin base2_0522.n × Fin base2_0522.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (13 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (12 : Fin 14))]

theorem base2_0522_unknowns : base2_0522.unknownList = base2_0522_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0522_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.cap 4), 1), (.pos (.cap 5), 1), (.pos (.cap 6), 1),
    (.pos (.floor {0, 1} [0, 1, 2]), 1), (.pos (.floor {1, 3} [0, 2, 4, 8]), 1), (.pos (.floor {2, 4} [0, 3, 5, 10]), 1),
    (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7, 13]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 8, 9, 11]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 9, 12]), 1),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 11, 12]), 1), (.pos (.contact 0 1), 2),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 3), 1),
    (.pos (.pair 1 6 (none : Option (Fin 14))), 1), (.pos (.pair 2 3 (none : Option (Fin 14))), 1), (.pos (.nosilent 0 8 2 4), 2),
    (.pos (.pair 2 5 (none : Option (Fin 14))), 1), (.pos (.sees 0 2 [3, 7, 10, 13]), 2), (.pos (.sees 0 5 [6, 9, 11, 12]), 2),
    (.pos (.sees 2 2 [3, 7, 10, 13]), 1), (.pos (.sees 3 5 [6, 9, 11, 12]), 1), (.pos (.sees 5 0 [1, 7, 13]), 1),
    (.pos (.sees 6 2 [3, 7, 10, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0522_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [7], [277], [1065], [8347], [2901], [4709], [1081], [6257], [], [], [], [], [], [], [], [], [9352], [6720], [9352], [6720], [8322], [9352]]

/-- The masks are those of the entries. -/
theorem base2_0522_leafM_ok : base2_0522_leafM = base2_0522_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base2_0522_plainE : base2_0522.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0522_inj : Function.Injective base2_0522.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0522_ok : Leaf.okPart base2_0522 [] base2_0522_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0522_chunk0 : Leaf.unkPartM base2_0522_leaf base2_0522_leafM (List.take 32 base2_0522_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0522_chunk1 : Leaf.unkPartM base2_0522_leaf base2_0522_leafM (List.take 32 (List.drop 32 base2_0522_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0522_chunk2 : Leaf.unkPartM base2_0522_leaf base2_0522_leafM (List.take 32 (List.drop 64 base2_0522_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0522_chunk3 : Leaf.unkPartM base2_0522_leaf base2_0522_leafM (List.take 32 (List.drop 96 base2_0522_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0522_chunk4 : Leaf.unkPartM base2_0522_leaf base2_0522_leafM (List.take 32 (List.drop 128 base2_0522_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0522_rest : Leaf.restPart base2_0522 base2_0522_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0522_checked : Leaf.check base2_0522 [] base2_0522_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0522) (ok := base2_0522_leaf) (chunks := [(List.take 32 base2_0522_U), (List.take 32 (List.drop 32 base2_0522_U)), (List.take 32 (List.drop 64 base2_0522_U)), (List.take 32 (List.drop 96 base2_0522_U)), (List.take 32 (List.drop 128 base2_0522_U))]) base2_0522_ok rfl ?_ base2_0522_leafM_ok ?_ base2_0522_rest
  · rw [base2_0522_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0522_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0522_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0522_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0522_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0522_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 523. A private group may be empty. -/
def base2_0523 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {1, 5}, {2, 5}, {3, 4}, {4, 5}, {0, 2, 3}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0523_nz : NeZero base2_0523.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0523_U : List (Fin base2_0523.n × Fin base2_0523.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (13 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (12 : Fin 14))]

theorem base2_0523_unknowns : base2_0523.unknownList = base2_0523_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0523_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.cap 4), 1), (.pos (.cap 5), 1), (.pos (.cap 6), 1),
    (.pos (.floor {1, 3} [0, 2, 4, 8]), 1), (.pos (.floor {2, 4} [0, 3, 5]), 1), (.pos (.floor {3, 4} [0, 4, 5, 11]), 1),
    (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7, 13]), 1), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 9, 10]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 8, 11]), 1),
    (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 9, 12]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 10, 12]), 1), (.pos (.contact 0 1), 3),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 3), 3),
    (.pos (.pair 1 6 (none : Option (Fin 14))), 1), (.pos (.pair 2 3 (none : Option (Fin 14))), 1), (.pos (.nosilent 0 8 2 4), 1),
    (.pos (.sees 0 3 [4, 8, 11, 13]), 1), (.pos (.sees 0 5 [6, 9, 10, 12]), 2), (.pos (.sees 2 0 [1, 7, 13]), 1),
    (.pos (.sees 3 3 [4, 8, 11, 13]), 1), (.pos (.sees 4 5 [6, 9, 10, 12]), 1), (.pos (.sees 5 0 [1, 7, 13]), 1),
    (.pos (.sees 6 3 [4, 8, 11, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0523_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [277], [41], [2097], [8347], [1613], [2357], [4709], [5225], [], [], [], [], [], [], [], [10512], [5696], [8322], [10512], [5696], [8322], [10512]]

/-- The masks are those of the entries. -/
theorem base2_0523_leafM_ok : base2_0523_leafM = base2_0523_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base2_0523_plainE : base2_0523.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0523_inj : Function.Injective base2_0523.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0523_ok : Leaf.okPart base2_0523 [] base2_0523_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0523_chunk0 : Leaf.unkPartM base2_0523_leaf base2_0523_leafM (List.take 32 base2_0523_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0523_chunk1 : Leaf.unkPartM base2_0523_leaf base2_0523_leafM (List.take 32 (List.drop 32 base2_0523_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0523_chunk2 : Leaf.unkPartM base2_0523_leaf base2_0523_leafM (List.take 32 (List.drop 64 base2_0523_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0523_chunk3 : Leaf.unkPartM base2_0523_leaf base2_0523_leafM (List.take 32 (List.drop 96 base2_0523_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0523_chunk4 : Leaf.unkPartM base2_0523_leaf base2_0523_leafM (List.take 32 (List.drop 128 base2_0523_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0523_rest : Leaf.restPart base2_0523 base2_0523_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0523_checked : Leaf.check base2_0523 [] base2_0523_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0523) (ok := base2_0523_leaf) (chunks := [(List.take 32 base2_0523_U), (List.take 32 (List.drop 32 base2_0523_U)), (List.take 32 (List.drop 64 base2_0523_U)), (List.take 32 (List.drop 96 base2_0523_U)), (List.take 32 (List.drop 128 base2_0523_U))]) base2_0523_ok rfl ?_ base2_0523_leafM_ok ?_ base2_0523_rest
  · rw [base2_0523_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0523_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0523_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0523_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0523_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0523_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 524. A private group may be empty. -/
def base2_0524 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 4}, {1, 5}, {2, 3}, {3, 5}, {4, 5}, {0, 2, 3}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0524_nz : NeZero base2_0524.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0524_U : List (Fin base2_0524.n × Fin base2_0524.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (13 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (12 : Fin 14))]

theorem base2_0524_unknowns : base2_0524.unknownList = base2_0524_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0524_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 4), 1), (.pos (.cap 5), 1), (.pos (.cap 6), 1),
    (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 8]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7, 10, 13]), 1), (.pos (.floor {0, 3, 4} [0, 1, 4, 5]), 1),
    (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 11]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 8, 9, 12]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 11, 12]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.pair 1 2 (none : Option (Fin 14))), 1),
    (.pos (.pair 1 6 (none : Option (Fin 14))), 1), (.pos (.pair 2 4 (none : Option (Fin 14))), 1), (.pos (.nosilent 0 8 2 5), 1),
    (.pos (.sees 0 2 [3, 7, 10, 13]), 2), (.pos (.sees 0 5 [6, 9, 11, 12]), 1), (.pos (.sees 1 5 [6, 9, 11, 12]), 1),
    (.pos (.sees 2 2 [3, 7, 10, 13]), 1), (.pos (.sees 5 2 [3, 7, 10, 13]), 1), (.pos (.sees 6 2 [3, 7, 10, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0524_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [295], [9371], [51], [2645], [4965], [6257], [], [], [], [], [], [], [9352], [6720], [6720], [9352], [9352], [9352]]

/-- The masks are those of the entries. -/
theorem base2_0524_leafM_ok : base2_0524_leafM = base2_0524_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base2_0524_plainE : base2_0524.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0524_inj : Function.Injective base2_0524.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0524_ok : Leaf.okPart base2_0524 [] base2_0524_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0524_chunk0 : Leaf.unkPartM base2_0524_leaf base2_0524_leafM (List.take 32 base2_0524_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0524_chunk1 : Leaf.unkPartM base2_0524_leaf base2_0524_leafM (List.take 32 (List.drop 32 base2_0524_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0524_chunk2 : Leaf.unkPartM base2_0524_leaf base2_0524_leafM (List.take 32 (List.drop 64 base2_0524_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0524_chunk3 : Leaf.unkPartM base2_0524_leaf base2_0524_leafM (List.take 32 (List.drop 96 base2_0524_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0524_chunk4 : Leaf.unkPartM base2_0524_leaf base2_0524_leafM (List.take 32 (List.drop 128 base2_0524_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0524_rest : Leaf.restPart base2_0524 base2_0524_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0524_checked : Leaf.check base2_0524 [] base2_0524_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0524) (ok := base2_0524_leaf) (chunks := [(List.take 32 base2_0524_U), (List.take 32 (List.drop 32 base2_0524_U)), (List.take 32 (List.drop 64 base2_0524_U)), (List.take 32 (List.drop 96 base2_0524_U)), (List.take 32 (List.drop 128 base2_0524_U))]) base2_0524_ok rfl ?_ base2_0524_leafM_ok ?_ base2_0524_rest
  · rw [base2_0524_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0524_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0524_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0524_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0524_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0524_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 525. A private group may be empty. -/
def base2_0525 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 4}, {1, 5}, {2, 4}, {3, 5}, {4, 5}, {0, 2, 3}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0525_nz : NeZero base2_0525.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0525_U : List (Fin base2_0525.n × Fin base2_0525.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (13 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (12 : Fin 14))]

theorem base2_0525_unknowns : base2_0525.unknownList = base2_0525_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0525_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.cap 4), 1), (.pos (.cap 5), 1), (.pos (.cap 6), 1),
    (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7, 13]), 1), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 8, 10]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 11]), 1),
    (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 8, 9, 12]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 11, 12]), 1),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 3), 1),
    (.pos (.pair 1 6 (none : Option (Fin 14))), 1), (.pos (.pair 2 3 (none : Option (Fin 14))), 1), (.pos (.pair 2 4 (none : Option (Fin 14))), 1),
    (.pos (.nosilent 0 8 2 5), 1), (.pos (.sees 0 2 [3, 7, 10, 13]), 1), (.pos (.sees 0 5 [6, 9, 11, 12]), 1),
    (.pos (.sees 2 0 [1, 7, 13]), 1), (.pos (.sees 3 5 [6, 9, 11, 12]), 1), (.pos (.sees 5 0 [1, 7, 13]), 1),
    (.pos (.sees 6 2 [3, 7, 10, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0525_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [8347], [1325], [2645], [4965], [1081], [6257], [], [], [], [], [], [], [], [9352], [6720], [8322], [6720], [8322], [9352]]

/-- The masks are those of the entries. -/
theorem base2_0525_leafM_ok : base2_0525_leafM = base2_0525_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base2_0525_plainE : base2_0525.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0525_inj : Function.Injective base2_0525.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0525_ok : Leaf.okPart base2_0525 [] base2_0525_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0525_chunk0 : Leaf.unkPartM base2_0525_leaf base2_0525_leafM (List.take 32 base2_0525_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0525_chunk1 : Leaf.unkPartM base2_0525_leaf base2_0525_leafM (List.take 32 (List.drop 32 base2_0525_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0525_chunk2 : Leaf.unkPartM base2_0525_leaf base2_0525_leafM (List.take 32 (List.drop 64 base2_0525_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0525_chunk3 : Leaf.unkPartM base2_0525_leaf base2_0525_leafM (List.take 32 (List.drop 96 base2_0525_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0525_chunk4 : Leaf.unkPartM base2_0525_leaf base2_0525_leafM (List.take 32 (List.drop 128 base2_0525_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0525_rest : Leaf.restPart base2_0525 base2_0525_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0525_checked : Leaf.check base2_0525 [] base2_0525_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0525) (ok := base2_0525_leaf) (chunks := [(List.take 32 base2_0525_U), (List.take 32 (List.drop 32 base2_0525_U)), (List.take 32 (List.drop 64 base2_0525_U)), (List.take 32 (List.drop 96 base2_0525_U)), (List.take 32 (List.drop 128 base2_0525_U))]) base2_0525_ok rfl ?_ base2_0525_leafM_ok ?_ base2_0525_rest
  · rw [base2_0525_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0525_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0525_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0525_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0525_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0525_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 526. A private group may be empty. -/
def base2_0526 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 4}, {1, 5}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {0, 2, 3}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0526_nz : NeZero base2_0526.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0526_U : List (Fin base2_0526.n × Fin base2_0526.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (8 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (14 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (14 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (8 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (1 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (7 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (14 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (5 : Fin 15)), ((14 : Fin 15), (6 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (13 : Fin 15))]

theorem base2_0526_unknowns : base2_0526.unknownList = base2_0526_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0526_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 5), 2), (.pos (.cap 6), 1),
    (.pos (.cap 13), 1), (.pos (.paircap 8 12), 1), (.pos (.paircap 9 11), 1),
    (.pos (.floor {2} [0, 3]), 1), (.pos (.floor {1, 4} [0, 2, 5, 8]), 1), (.pos (.floor {3, 4} [0, 4, 5, 11]), 1),
    (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 8, 9, 13]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 10, 13]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 11, 12, 13]), 1),
    (.pos (.contact 0 1), 3), (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 3), 2),
    (.pos (.pair 1 5 (none : Option (Fin 15))), 1), (.pos (.nosilent 0 8 2 5), 1), (.pos (.sees 0 2 [3, 7, 10, 14]), 1),
    (.pos (.sees 0 3 [4, 11, 12, 14]), 1), (.pos (.sees 0 5 [6, 9, 10, 12, 13]), 1), (.pos (.sees 5 0 [1, 7, 14]), 1),
    (.pos (.sees 5 2 [3, 7, 10, 14]), 1), (.pos (.sees 6 0 [1, 7, 14]), 1), (.pos (.sees 9 4 [5, 8, 11, 13]), 1),
    (.pos (.sees 12 4 [5, 8, 11, 13]), 1), (.pos (.sees 13 0 [1, 7, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0526_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [9], [293], [2097], [9061], [9321], [14449], [], [], [], [], [], [17544], [22544], [13888], [16514], [17544], [16514], [10528], [10528], [16514]]

/-- The masks are those of the entries. -/
theorem base2_0526_leafM_ok : base2_0526_leafM = base2_0526_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base2_0526_plainE : base2_0526.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0526_inj : Function.Injective base2_0526.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0526_ok : Leaf.okPart base2_0526 [] base2_0526_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0526_chunk0 : Leaf.unkPartM base2_0526_leaf base2_0526_leafM (List.take 32 base2_0526_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0526_chunk1 : Leaf.unkPartM base2_0526_leaf base2_0526_leafM (List.take 32 (List.drop 32 base2_0526_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0526_chunk2 : Leaf.unkPartM base2_0526_leaf base2_0526_leafM (List.take 32 (List.drop 64 base2_0526_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0526_chunk3 : Leaf.unkPartM base2_0526_leaf base2_0526_leafM (List.take 32 (List.drop 96 base2_0526_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0526_chunk4 : Leaf.unkPartM base2_0526_leaf base2_0526_leafM (List.take 32 (List.drop 128 base2_0526_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0526_rest : Leaf.restPart base2_0526 base2_0526_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0526_checked : Leaf.check base2_0526 [] base2_0526_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0526) (ok := base2_0526_leaf) (chunks := [(List.take 32 base2_0526_U), (List.take 32 (List.drop 32 base2_0526_U)), (List.take 32 (List.drop 64 base2_0526_U)), (List.take 32 (List.drop 96 base2_0526_U)), (List.take 32 (List.drop 128 base2_0526_U))]) base2_0526_ok rfl ?_ base2_0526_leafM_ok ?_ base2_0526_rest
  · rw [base2_0526_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0526_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0526_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0526_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0526_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0526_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 527. A private group may be empty. -/
def base2_0527 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 5}, {2, 3}, {3, 4}, {4, 5}, {0, 2, 3}],
   [7, 4, 4, 3, 3, 3, 2, 1, 2, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0527_nz : NeZero base2_0527.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0527_U : List (Fin base2_0527.n × Fin base2_0527.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (12 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (6 : Fin 13)), ((12 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (11 : Fin 13))]

theorem base2_0527_unknowns : base2_0527.unknownList = base2_0527_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0527_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 6), 1), (.pos (.floor {1, 5} [0, 2, 6, 8]), 1),
    (.pos (.floor {4, 5} [0, 5, 6, 11]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.pair 1 6 (none : Option (Fin 13))), 1), (.pos (.sees 0 3 [4, 9, 10, 12]), 1),
    (.pos (.sees 6 2 [3, 7, 9, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0527_leafM : List (List ℕ) :=
  [[], [], [325], [2145], [], [], [], [], [5648], [4744]]

/-- The masks are those of the entries. -/
theorem base2_0527_leafM_ok : base2_0527_leafM = base2_0527_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base2_0527_plainE : base2_0527.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0527_inj : Function.Injective base2_0527.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0527_ok : Leaf.okPart base2_0527 [] base2_0527_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0527_chunk0 : Leaf.unkPartM base2_0527_leaf base2_0527_leafM (List.take 32 base2_0527_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0527_chunk1 : Leaf.unkPartM base2_0527_leaf base2_0527_leafM (List.take 32 (List.drop 32 base2_0527_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0527_chunk2 : Leaf.unkPartM base2_0527_leaf base2_0527_leafM (List.take 32 (List.drop 64 base2_0527_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0527_chunk3 : Leaf.unkPartM base2_0527_leaf base2_0527_leafM (List.take 32 (List.drop 96 base2_0527_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0527_rest : Leaf.restPart base2_0527 base2_0527_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0527_checked : Leaf.check base2_0527 [] base2_0527_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0527) (ok := base2_0527_leaf) (chunks := [(List.take 32 base2_0527_U), (List.take 32 (List.drop 32 base2_0527_U)), (List.take 32 (List.drop 64 base2_0527_U)), (List.take 32 (List.drop 96 base2_0527_U))]) base2_0527_ok rfl ?_ base2_0527_leafM_ok ?_ base2_0527_rest
  · rw [base2_0527_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0527_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0527_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0527_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0527_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 528. A private group may be empty. -/
def base2_0528 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 5}, {2, 4}, {3, 4}, {3, 5}, {4, 5}, {0, 2, 3}],
   [7, 4, 4, 3, 3, 3, 2, 1, 2, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0528_nz : NeZero base2_0528.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0528_U : List (Fin base2_0528.n × Fin base2_0528.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (13 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (12 : Fin 14))]

theorem base2_0528_unknowns : base2_0528.unknownList = base2_0528_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0528_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.cap 4), 1), (.pos (.cap 5), 1), (.pos (.cap 6), 1),
    (.pos (.floor {2, 4} [0, 3, 5, 9]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7, 13]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 8, 11]), 1),
    (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 8, 12]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 10, 11, 12]), 1), (.pos (.floor {1, 2, 3, 4} [0, 2, 3, 4, 5, 9, 10]), 1),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 3), 1),
    (.pos (.pair 1 6 (none : Option (Fin 14))), 1), (.pos (.pair 2 3 (none : Option (Fin 14))), 1), (.pos (.sees 0 2 [3, 7, 9, 13]), 1),
    (.pos (.sees 0 5 [6, 8, 11, 12]), 1), (.pos (.sees 2 0 [1, 7, 13]), 1), (.pos (.sees 3 5 [6, 8, 11, 12]), 1),
    (.pos (.sees 5 0 [1, 7, 13]), 1), (.pos (.sees 6 2 [3, 7, 9, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0528_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [553], [8347], [2389], [4453], [7281], [1597], [], [], [], [], [], [8840], [6464], [8322], [6464], [8322], [8840]]

/-- The masks are those of the entries. -/
theorem base2_0528_leafM_ok : base2_0528_leafM = base2_0528_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base2_0528_plainE : base2_0528.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0528_inj : Function.Injective base2_0528.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0528_ok : Leaf.okPart base2_0528 [] base2_0528_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0528_chunk0 : Leaf.unkPartM base2_0528_leaf base2_0528_leafM (List.take 32 base2_0528_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0528_chunk1 : Leaf.unkPartM base2_0528_leaf base2_0528_leafM (List.take 32 (List.drop 32 base2_0528_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0528_chunk2 : Leaf.unkPartM base2_0528_leaf base2_0528_leafM (List.take 32 (List.drop 64 base2_0528_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0528_chunk3 : Leaf.unkPartM base2_0528_leaf base2_0528_leafM (List.take 32 (List.drop 96 base2_0528_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0528_chunk4 : Leaf.unkPartM base2_0528_leaf base2_0528_leafM (List.take 32 (List.drop 128 base2_0528_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0528_rest : Leaf.restPart base2_0528 base2_0528_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0528_checked : Leaf.check base2_0528 [] base2_0528_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0528) (ok := base2_0528_leaf) (chunks := [(List.take 32 base2_0528_U), (List.take 32 (List.drop 32 base2_0528_U)), (List.take 32 (List.drop 64 base2_0528_U)), (List.take 32 (List.drop 96 base2_0528_U)), (List.take 32 (List.drop 128 base2_0528_U))]) base2_0528_ok rfl ?_ base2_0528_leafM_ok ?_ base2_0528_rest
  · rw [base2_0528_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0528_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0528_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0528_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0528_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0528_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 529. A private group may be empty. -/
def base2_0529 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 5}, {2, 5}, {3, 4}, {4, 5}, {0, 2, 3}],
   [7, 4, 4, 3, 3, 3, 2, 1, 2, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0529_nz : NeZero base2_0529.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0529_U : List (Fin base2_0529.n × Fin base2_0529.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (12 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (6 : Fin 13)), ((12 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (11 : Fin 13))]

theorem base2_0529_unknowns : base2_0529.unknownList = base2_0529_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0529_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.cap 4), 1), (.pos (.cap 5), 1), (.pos (.cap 6), 1),
    (.pos (.floor {1, 2} [0, 2, 3]), 1), (.pos (.floor {2, 4} [0, 3, 5]), 1), (.pos (.floor {3, 4} [0, 4, 5, 10]), 2),
    (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7, 12]), 1), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 8, 9]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 8, 11]), 1),
    (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 9, 11]), 1), (.pos (.contact 0 1), 3), (.pos (.contact 0 2), 2),
    (.pos (.pair 1 2 (none : Option (Fin 13))), 1), (.pos (.nosilent 0 7 1 3), 3), (.pos (.pair 1 6 (none : Option (Fin 13))), 1),
    (.pos (.pair 2 4 (none : Option (Fin 13))), 1), (.pos (.pair 2 5 (none : Option (Fin 13))), 1), (.pos (.sees 0 3 [4, 10, 12]), 2),
    (.pos (.sees 0 5 [6, 8, 9, 11]), 2), (.pos (.sees 2 3 [4, 10, 12]), 1), (.pos (.sees 3 3 [4, 10, 12]), 1),
    (.pos (.sees 4 5 [6, 8, 9, 11]), 1), (.pos (.sees 5 0 [1, 7, 12]), 1), (.pos (.sees 6 3 [4, 10, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0529_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [13], [41], [1073], [4251], [845], [2405], [2665], [], [], [], [], [], [], [], [5136], [2880], [5136], [5136], [2880], [4226], [5136]]

/-- The masks are those of the entries. -/
theorem base2_0529_leafM_ok : base2_0529_leafM = base2_0529_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base2_0529_plainE : base2_0529.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0529_inj : Function.Injective base2_0529.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0529_ok : Leaf.okPart base2_0529 [] base2_0529_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0529_chunk0 : Leaf.unkPartM base2_0529_leaf base2_0529_leafM (List.take 32 base2_0529_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0529_chunk1 : Leaf.unkPartM base2_0529_leaf base2_0529_leafM (List.take 32 (List.drop 32 base2_0529_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0529_chunk2 : Leaf.unkPartM base2_0529_leaf base2_0529_leafM (List.take 32 (List.drop 64 base2_0529_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0529_chunk3 : Leaf.unkPartM base2_0529_leaf base2_0529_leafM (List.take 32 (List.drop 96 base2_0529_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0529_rest : Leaf.restPart base2_0529 base2_0529_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0529_checked : Leaf.check base2_0529 [] base2_0529_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0529) (ok := base2_0529_leaf) (chunks := [(List.take 32 base2_0529_U), (List.take 32 (List.drop 32 base2_0529_U)), (List.take 32 (List.drop 64 base2_0529_U)), (List.take 32 (List.drop 96 base2_0529_U))]) base2_0529_ok rfl ?_ base2_0529_leafM_ok ?_ base2_0529_rest
  · rw [base2_0529_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0529_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0529_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0529_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0529_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 530. A private group may be empty. -/
def base2_0530 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 2}, {1, 3}, {3, 4}, {3, 5}, {4, 5}, {0, 2, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0530_nz : NeZero base2_0530.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0530_U : List (Fin base2_0530.n × Fin base2_0530.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (10 : Fin 14))]

theorem base2_0530_unknowns : base2_0530.unknownList = base2_0530_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0530_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 4), 1), (.pos (.cap 5), 1),
    (.pos (.paircap 6 10), 1), (.pos (.floor {1, 3} [0, 2, 4, 9]), 1), (.pos (.floor {2, 4} [0, 3, 5]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 10]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 10, 11, 12]), 1), (.pos (.contact 0 1), 2),
    (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 3), 1), (.pos (.pair 1 4 (none : Option (Fin 14))), 1),
    (.pos (.nosilent 0 8 2 3), 1), (.pos (.nosilent 0 9 2 4), 1), (.pos (.sees 0 2 [3, 7, 8, 13]), 1),
    (.pos (.sees 0 5 [6, 11, 12, 13]), 1), (.pos (.sees 4 2 [3, 7, 8, 13]), 1), (.pos (.sees 5 0 [1, 7, 13]), 1),
    (.pos (.sees 5 1 [2, 8, 9]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0530_leafM : List (List ℕ) :=
  [[], [], [], [], [533], [41], [1073], [7281], [], [], [], [], [], [], [8584], [14400], [8584], [8322], [772]]

/-- The masks are those of the entries. -/
theorem base2_0530_leafM_ok : base2_0530_leafM = base2_0530_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base2_0530_plainE : base2_0530.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0530_inj : Function.Injective base2_0530.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0530_ok : Leaf.okPart base2_0530 [] base2_0530_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0530_chunk0 : Leaf.unkPartM base2_0530_leaf base2_0530_leafM (List.take 32 base2_0530_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0530_chunk1 : Leaf.unkPartM base2_0530_leaf base2_0530_leafM (List.take 32 (List.drop 32 base2_0530_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0530_chunk2 : Leaf.unkPartM base2_0530_leaf base2_0530_leafM (List.take 32 (List.drop 64 base2_0530_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0530_chunk3 : Leaf.unkPartM base2_0530_leaf base2_0530_leafM (List.take 32 (List.drop 96 base2_0530_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0530_chunk4 : Leaf.unkPartM base2_0530_leaf base2_0530_leafM (List.take 32 (List.drop 128 base2_0530_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0530_rest : Leaf.restPart base2_0530 base2_0530_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0530_checked : Leaf.check base2_0530 [] base2_0530_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0530) (ok := base2_0530_leaf) (chunks := [(List.take 32 base2_0530_U), (List.take 32 (List.drop 32 base2_0530_U)), (List.take 32 (List.drop 64 base2_0530_U)), (List.take 32 (List.drop 96 base2_0530_U)), (List.take 32 (List.drop 128 base2_0530_U))]) base2_0530_ok rfl ?_ base2_0530_leafM_ok ?_ base2_0530_rest
  · rw [base2_0530_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0530_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0530_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0530_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0530_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0530_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 531. A private group may be empty. -/
def base2_0531 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 2}, {1, 5}, {3, 4}, {3, 5}, {4, 5}, {0, 2, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 2, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0531_nz : NeZero base2_0531.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0531_U : List (Fin base2_0531.n × Fin base2_0531.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (10 : Fin 14))]

theorem base2_0531_unknowns : base2_0531.unknownList = base2_0531_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0531_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 4), 1), (.pos (.floor {2, 3} [0, 3, 4]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 10]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.nosilent 0 8 2 3), 1), (.pos (.pair 4 6 (some 11 : Option (Fin 14))), 1),
    (.pos (.sees 0 5 [6, 9, 11, 12, 13]), 1), (.pos (.sees 4 0 [1, 7, 13]), 1), (.pos (.sees 4 1 [2, 8, 9]), 1),
    (.pos (.sees 12 3 [4, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0531_leafM : List (List ℕ) :=
  [[], [], [25], [1073], [], [], [], [], [], [14912], [8322], [772], [3088]]

/-- The masks are those of the entries. -/
theorem base2_0531_leafM_ok : base2_0531_leafM = base2_0531_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base2_0531_plainE : base2_0531.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0531_inj : Function.Injective base2_0531.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0531_ok : Leaf.okPart base2_0531 [] base2_0531_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0531_chunk0 : Leaf.unkPartM base2_0531_leaf base2_0531_leafM (List.take 32 base2_0531_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0531_chunk1 : Leaf.unkPartM base2_0531_leaf base2_0531_leafM (List.take 32 (List.drop 32 base2_0531_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0531_chunk2 : Leaf.unkPartM base2_0531_leaf base2_0531_leafM (List.take 32 (List.drop 64 base2_0531_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0531_chunk3 : Leaf.unkPartM base2_0531_leaf base2_0531_leafM (List.take 32 (List.drop 96 base2_0531_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0531_chunk4 : Leaf.unkPartM base2_0531_leaf base2_0531_leafM (List.take 32 (List.drop 128 base2_0531_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0531_rest : Leaf.restPart base2_0531 base2_0531_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0531_checked : Leaf.check base2_0531 [] base2_0531_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0531) (ok := base2_0531_leaf) (chunks := [(List.take 32 base2_0531_U), (List.take 32 (List.drop 32 base2_0531_U)), (List.take 32 (List.drop 64 base2_0531_U)), (List.take 32 (List.drop 96 base2_0531_U)), (List.take 32 (List.drop 128 base2_0531_U))]) base2_0531_ok rfl ?_ base2_0531_leafM_ok ?_ base2_0531_rest
  · rw [base2_0531_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0531_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0531_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0531_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0531_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0531_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 532. A private group may be empty. -/
def base2_0532 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {1, 4}, {2, 3}, {3, 5}, {4, 5}, {0, 2, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0532_nz : NeZero base2_0532.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0532_U : List (Fin base2_0532.n × Fin base2_0532.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base2_0532_unknowns : base2_0532.unknownList = base2_0532_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0532_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 4), 1), (.pos (.cap 5), 1),
    (.pos (.floor {0, 4} [0, 1, 5]), 1), (.pos (.floor {2, 3} [0, 3, 4, 10]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 8, 9]), 1),
    (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 11, 12]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.nosilent 0 8 2 4), 1), (.pos (.nosilent 0 9 2 5), 1),
    (.pos (.sees 0 2 [3, 7, 10, 13]), 1), (.pos (.sees 0 5 [6, 11, 12, 13]), 1), (.pos (.sees 4 0 [1, 7, 13]), 1),
    (.pos (.sees 5 2 [3, 7, 10, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0532_leafM : List (List ℕ) :=
  [[], [], [], [35], [1049], [821], [6257], [], [], [], [], [], [9352], [14400], [8322], [9352]]

/-- The masks are those of the entries. -/
theorem base2_0532_leafM_ok : base2_0532_leafM = base2_0532_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base2_0532_plainE : base2_0532.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0532_inj : Function.Injective base2_0532.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0532_ok : Leaf.okPart base2_0532 [] base2_0532_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0532_chunk0 : Leaf.unkPartM base2_0532_leaf base2_0532_leafM (List.take 32 base2_0532_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0532_chunk1 : Leaf.unkPartM base2_0532_leaf base2_0532_leafM (List.take 32 (List.drop 32 base2_0532_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0532_chunk2 : Leaf.unkPartM base2_0532_leaf base2_0532_leafM (List.take 32 (List.drop 64 base2_0532_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0532_chunk3 : Leaf.unkPartM base2_0532_leaf base2_0532_leafM (List.take 32 (List.drop 96 base2_0532_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0532_chunk4 : Leaf.unkPartM base2_0532_leaf base2_0532_leafM (List.take 32 (List.drop 128 base2_0532_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0532_rest : Leaf.restPart base2_0532 base2_0532_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0532_checked : Leaf.check base2_0532 [] base2_0532_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0532) (ok := base2_0532_leaf) (chunks := [(List.take 32 base2_0532_U), (List.take 32 (List.drop 32 base2_0532_U)), (List.take 32 (List.drop 64 base2_0532_U)), (List.take 32 (List.drop 96 base2_0532_U)), (List.take 32 (List.drop 128 base2_0532_U))]) base2_0532_ok rfl ?_ base2_0532_leafM_ok ?_ base2_0532_rest
  · rw [base2_0532_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0532_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0532_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0532_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0532_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0532_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 533. A private group may be empty. -/
def base2_0533 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {1, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {0, 2, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0533_nz : NeZero base2_0533.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0533_U : List (Fin base2_0533.n × Fin base2_0533.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (8 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (14 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (8 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (1 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (7 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((11 : Fin 15), (14 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (5 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (11 : Fin 15))]

theorem base2_0533_unknowns : base2_0533.unknownList = base2_0533_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0533_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 1), (.pos (.cap 4), 1),
    (.pos (.cap 5), 1), (.pos (.paircap 6 11), 1), (.pos (.floor {1, 3} [0, 2, 4, 8]), 1),
    (.pos (.floor {1, 4} [0, 2, 5, 9]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 8, 9, 11]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 11, 12, 13]), 1),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 3), 1), (.pos (.pair 1 2 (none : Option (Fin 15))), 1),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.pair 1 4 (none : Option (Fin 15))), 1), (.pos (.pair 1 5 (none : Option (Fin 15))), 1),
    (.pos (.pair 2 3 (none : Option (Fin 15))), 1), (.pos (.sees 0 2 [3, 7, 10, 14]), 1), (.pos (.sees 0 5 [6, 10, 12, 13, 14]), 1),
    (.pos (.sees 2 5 [6, 10, 12, 13, 14]), 1), (.pos (.sees 4 2 [3, 7, 10, 14]), 1), (.pos (.sees 5 2 [3, 7, 10, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0533_leafM : List (List ℕ) :=
  [[], [], [], [], [], [277], [549], [2869], [14449], [], [], [], [], [], [], [], [17544], [29760], [29760], [17544], [17544]]

/-- The masks are those of the entries. -/
theorem base2_0533_leafM_ok : base2_0533_leafM = base2_0533_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base2_0533_plainE : base2_0533.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0533_inj : Function.Injective base2_0533.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0533_ok : Leaf.okPart base2_0533 [] base2_0533_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0533_chunk0 : Leaf.unkPartM base2_0533_leaf base2_0533_leafM (List.take 32 base2_0533_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0533_chunk1 : Leaf.unkPartM base2_0533_leaf base2_0533_leafM (List.take 32 (List.drop 32 base2_0533_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0533_chunk2 : Leaf.unkPartM base2_0533_leaf base2_0533_leafM (List.take 32 (List.drop 64 base2_0533_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0533_chunk3 : Leaf.unkPartM base2_0533_leaf base2_0533_leafM (List.take 32 (List.drop 96 base2_0533_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0533_chunk4 : Leaf.unkPartM base2_0533_leaf base2_0533_leafM (List.take 32 (List.drop 128 base2_0533_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0533_rest : Leaf.restPart base2_0533 base2_0533_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0533_checked : Leaf.check base2_0533 [] base2_0533_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0533) (ok := base2_0533_leaf) (chunks := [(List.take 32 base2_0533_U), (List.take 32 (List.drop 32 base2_0533_U)), (List.take 32 (List.drop 64 base2_0533_U)), (List.take 32 (List.drop 96 base2_0533_U)), (List.take 32 (List.drop 128 base2_0533_U))]) base2_0533_ok rfl ?_ base2_0533_leafM_ok ?_ base2_0533_rest
  · rw [base2_0533_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0533_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0533_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0533_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0533_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0533_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 534. A private group may be empty. -/
def base2_0534 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {1, 5}, {2, 3}, {3, 4}, {4, 5}, {0, 2, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0534_nz : NeZero base2_0534.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0534_U : List (Fin base2_0534.n × Fin base2_0534.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (13 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (11 : Fin 14))]

theorem base2_0534_unknowns : base2_0534.unknownList = base2_0534_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0534_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 8), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.cap 4), 4), (.pos (.cap 5), 1), (.pos (.floor {0, 2} [0, 1, 3, 7]), 1),
    (.pos (.floor {1, 2} [0, 2, 3]), 1), (.pos (.floor {1, 3} [0, 2, 4, 8]), 3), (.pos (.floor {2, 3} [0, 3, 4, 10]), 3),
    (.pos (.floor {2, 4} [0, 3, 5]), 1), (.pos (.floor {3, 4} [0, 4, 5, 11]), 3), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 10]), 1),
    (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 8, 11]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 9, 12]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10, 11]), 1),
    (.pos (.contact 0 1), 7), (.pos (.contact 0 2), 2), (.pos (.contact 0 5), 2),
    (.pos (.nosilent 0 7 1 3), 6), (.pos (.pair 1 4 (none : Option (Fin 14))), 4), (.pos (.nosilent 0 8 2 4), 3),
    (.pos (.sees 0 2 [3, 7, 10, 13]), 1), (.pos (.sees 0 5 [6, 9, 12, 13]), 7), (.pos (.sees 2 0 [1, 7, 13]), 1),
    (.pos (.sees 3 5 [6, 9, 12, 13]), 1), (.pos (.sees 4 5 [6, 9, 12, 13]), 4), (.pos (.sees 5 0 [1, 7, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0534_leafM : List (List ℕ) :=
  [[], [], [], [], [], [139], [13], [277], [1049], [41], [2097], [1309], [2357], [4709], [3129], [], [], [], [], [], [], [9352], [12864], [8322], [12864], [12864], [8322]]

/-- The masks are those of the entries. -/
theorem base2_0534_leafM_ok : base2_0534_leafM = base2_0534_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base2_0534_plainE : base2_0534.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0534_inj : Function.Injective base2_0534.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0534_ok : Leaf.okPart base2_0534 [] base2_0534_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0534_chunk0 : Leaf.unkPartM base2_0534_leaf base2_0534_leafM (List.take 32 base2_0534_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0534_chunk1 : Leaf.unkPartM base2_0534_leaf base2_0534_leafM (List.take 32 (List.drop 32 base2_0534_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0534_chunk2 : Leaf.unkPartM base2_0534_leaf base2_0534_leafM (List.take 32 (List.drop 64 base2_0534_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0534_chunk3 : Leaf.unkPartM base2_0534_leaf base2_0534_leafM (List.take 32 (List.drop 96 base2_0534_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0534_chunk4 : Leaf.unkPartM base2_0534_leaf base2_0534_leafM (List.take 32 (List.drop 128 base2_0534_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0534_rest : Leaf.restPart base2_0534 base2_0534_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0534_checked : Leaf.check base2_0534 [] base2_0534_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0534) (ok := base2_0534_leaf) (chunks := [(List.take 32 base2_0534_U), (List.take 32 (List.drop 32 base2_0534_U)), (List.take 32 (List.drop 64 base2_0534_U)), (List.take 32 (List.drop 96 base2_0534_U)), (List.take 32 (List.drop 128 base2_0534_U))]) base2_0534_ok rfl ?_ base2_0534_leafM_ok ?_ base2_0534_rest
  · rw [base2_0534_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0534_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0534_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0534_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0534_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0534_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 535. A private group may be empty. -/
def base2_0535 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {1, 5}, {2, 4}, {3, 4}, {3, 5}, {4, 5}, {0, 2, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0535_nz : NeZero base2_0535.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0535_U : List (Fin base2_0535.n × Fin base2_0535.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (8 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (14 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (8 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (1 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (7 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (14 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (5 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (11 : Fin 15))]

theorem base2_0535_unknowns : base2_0535.unknownList = base2_0535_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0535_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 2), 1), (.pos (.cap 4), 1),
    (.pos (.cap 5), 1), (.pos (.cap 6), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.floor {2, 4} [0, 3, 5, 10]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 8, 11]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 8, 9, 12]), 1),
    (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 9, 13]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 11, 12, 13]), 1), (.pos (.contact 0 1), 3),
    (.pos (.contact 0 2), 1), (.pos (.pair 1 2 (none : Option (Fin 15))), 1), (.pos (.nosilent 0 7 1 3), 1),
    (.pos (.pair 1 4 (none : Option (Fin 15))), 1), (.pos (.pair 1 6 (none : Option (Fin 15))), 1), (.pos (.nosilent 0 8 2 4), 1),
    (.pos (.sees 0 2 [3, 7, 10, 14]), 2), (.pos (.sees 0 5 [6, 9, 12, 13, 14]), 1), (.pos (.sees 2 2 [3, 7, 10, 14]), 1),
    (.pos (.sees 4 2 [3, 7, 10, 14]), 1), (.pos (.sees 5 0 [1, 7, 14]), 1), (.pos (.sees 6 2 [3, 7, 10, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0535_leafM : List (List ℕ) :=
  [[], [], [], [], [], [17], [1065], [2357], [4949], [8805], [14449], [], [], [], [], [], [], [], [17544], [29248], [17544], [17544], [16514], [17544]]

/-- The masks are those of the entries. -/
theorem base2_0535_leafM_ok : base2_0535_leafM = base2_0535_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base2_0535_plainE : base2_0535.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0535_inj : Function.Injective base2_0535.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0535_ok : Leaf.okPart base2_0535 [] base2_0535_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0535_chunk0 : Leaf.unkPartM base2_0535_leaf base2_0535_leafM (List.take 32 base2_0535_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0535_chunk1 : Leaf.unkPartM base2_0535_leaf base2_0535_leafM (List.take 32 (List.drop 32 base2_0535_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0535_chunk2 : Leaf.unkPartM base2_0535_leaf base2_0535_leafM (List.take 32 (List.drop 64 base2_0535_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0535_chunk3 : Leaf.unkPartM base2_0535_leaf base2_0535_leafM (List.take 32 (List.drop 96 base2_0535_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0535_chunk4 : Leaf.unkPartM base2_0535_leaf base2_0535_leafM (List.take 32 (List.drop 128 base2_0535_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0535_rest : Leaf.restPart base2_0535 base2_0535_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0535_checked : Leaf.check base2_0535 [] base2_0535_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0535) (ok := base2_0535_leaf) (chunks := [(List.take 32 base2_0535_U), (List.take 32 (List.drop 32 base2_0535_U)), (List.take 32 (List.drop 64 base2_0535_U)), (List.take 32 (List.drop 96 base2_0535_U)), (List.take 32 (List.drop 128 base2_0535_U))]) base2_0535_ok rfl ?_ base2_0535_leafM_ok ?_ base2_0535_rest
  · rw [base2_0535_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0535_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0535_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0535_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0535_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0535_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 536. A private group may be empty. -/
def base2_0536 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 3}, {1, 5}, {2, 5}, {3, 4}, {4, 5}, {0, 2, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0536_nz : NeZero base2_0536.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0536_U : List (Fin base2_0536.n × Fin base2_0536.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((11 : Fin 14), (13 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (11 : Fin 14))]

theorem base2_0536_unknowns : base2_0536.unknownList = base2_0536_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0536_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 4), 1), (.pos (.floor {1, 3} [0, 2, 4, 8]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 11]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.pair 1 4 (none : Option (Fin 14))), 1), (.pos (.pair 3 4 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 5 [6, 9, 10, 12, 13]), 1), (.pos (.sees 4 5 [6, 9, 10, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0536_leafM : List (List ℕ) :=
  [[], [], [277], [2097], [], [], [], [], [], [13888], [13888]]

/-- The masks are those of the entries. -/
theorem base2_0536_leafM_ok : base2_0536_leafM = base2_0536_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base2_0536_plainE : base2_0536.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0536_inj : Function.Injective base2_0536.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0536_ok : Leaf.okPart base2_0536 [] base2_0536_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0536_chunk0 : Leaf.unkPartM base2_0536_leaf base2_0536_leafM (List.take 32 base2_0536_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0536_chunk1 : Leaf.unkPartM base2_0536_leaf base2_0536_leafM (List.take 32 (List.drop 32 base2_0536_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0536_chunk2 : Leaf.unkPartM base2_0536_leaf base2_0536_leafM (List.take 32 (List.drop 64 base2_0536_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0536_chunk3 : Leaf.unkPartM base2_0536_leaf base2_0536_leafM (List.take 32 (List.drop 96 base2_0536_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0536_chunk4 : Leaf.unkPartM base2_0536_leaf base2_0536_leafM (List.take 32 (List.drop 128 base2_0536_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0536_rest : Leaf.restPart base2_0536 base2_0536_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0536_checked : Leaf.check base2_0536 [] base2_0536_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0536) (ok := base2_0536_leaf) (chunks := [(List.take 32 base2_0536_U), (List.take 32 (List.drop 32 base2_0536_U)), (List.take 32 (List.drop 64 base2_0536_U)), (List.take 32 (List.drop 96 base2_0536_U)), (List.take 32 (List.drop 128 base2_0536_U))]) base2_0536_ok rfl ?_ base2_0536_leafM_ok ?_ base2_0536_rest
  · rw [base2_0536_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0536_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0536_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0536_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0536_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0536_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 537. A private group may be empty. -/
def base2_0537 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 5}, {2, 3}, {3, 4}, {4, 5}, {0, 2, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 2, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0537_nz : NeZero base2_0537.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0537_U : List (Fin base2_0537.n × Fin base2_0537.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (12 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (10 : Fin 13))]

theorem base2_0537_unknowns : base2_0537.unknownList = base2_0537_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0537_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 4), 1), (.pos (.floor {2, 3} [0, 3, 4, 9]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 10]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.pair 1 4 (none : Option (Fin 13))), 1), (.pos (.pair 2 4 (none : Option (Fin 13))), 1),
    (.pos (.sees 0 5 [6, 8, 11, 12]), 1), (.pos (.sees 4 5 [6, 8, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0537_leafM : List (List ℕ) :=
  [[], [], [537], [1073], [], [], [], [], [], [6464], [6464]]

/-- The masks are those of the entries. -/
theorem base2_0537_leafM_ok : base2_0537_leafM = base2_0537_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base2_0537_plainE : base2_0537.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0537_inj : Function.Injective base2_0537.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0537_ok : Leaf.okPart base2_0537 [] base2_0537_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0537_chunk0 : Leaf.unkPartM base2_0537_leaf base2_0537_leafM (List.take 32 base2_0537_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0537_chunk1 : Leaf.unkPartM base2_0537_leaf base2_0537_leafM (List.take 32 (List.drop 32 base2_0537_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0537_chunk2 : Leaf.unkPartM base2_0537_leaf base2_0537_leafM (List.take 32 (List.drop 64 base2_0537_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0537_chunk3 : Leaf.unkPartM base2_0537_leaf base2_0537_leafM (List.take 32 (List.drop 96 base2_0537_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0537_rest : Leaf.restPart base2_0537 base2_0537_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0537_checked : Leaf.check base2_0537 [] base2_0537_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0537) (ok := base2_0537_leaf) (chunks := [(List.take 32 base2_0537_U), (List.take 32 (List.drop 32 base2_0537_U)), (List.take 32 (List.drop 64 base2_0537_U)), (List.take 32 (List.drop 96 base2_0537_U))]) base2_0537_ok rfl ?_ base2_0537_leafM_ok ?_ base2_0537_rest
  · rw [base2_0537_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0537_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0537_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0537_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0537_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 538. A private group may be empty. -/
def base2_0538 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {1, 5}, {2, 5}, {3, 4}, {0, 2, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 2, 1, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0538_nz : NeZero base2_0538.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0538_U : List (Fin base2_0538.n × Fin base2_0538.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (7 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((2 : Fin 12), (11 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (8 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (8 : Fin 12)), ((4 : Fin 12), (9 : Fin 12)), ((4 : Fin 12), (11 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (9 : Fin 12)), ((5 : Fin 12), (11 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (10 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (2 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (10 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (3 : Fin 12)), ((8 : Fin 12), (4 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (7 : Fin 12)), ((8 : Fin 12), (10 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (4 : Fin 12)), ((9 : Fin 12), (5 : Fin 12)), ((9 : Fin 12), (10 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (6 : Fin 12)), ((10 : Fin 12), (7 : Fin 12)), ((10 : Fin 12), (8 : Fin 12)), ((10 : Fin 12), (9 : Fin 12)), ((10 : Fin 12), (11 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (2 : Fin 12)), ((11 : Fin 12), (4 : Fin 12)), ((11 : Fin 12), (5 : Fin 12)), ((11 : Fin 12), (10 : Fin 12))]

theorem base2_0538_unknowns : base2_0538.unknownList = base2_0538_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0538_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 3), 1), (.pos (.paircap 4 5), 3), (.pos (.paircap 6 7), 1),
    (.pos (.paircap 7 8), 1), (.pos (.floor {0, 2} [0, 1, 3, 7]), 1), (.pos (.floor {1, 2} [0, 2, 3]), 1),
    (.pos (.impossibleFloor {3, 4} [0, 4, 5, 10]), 3), (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 10]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 10]), 1),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10]), 1), (.pos (.floor {0, 1, 2, 5} [0, 1, 2, 3, 6, 7, 8, 9, 11]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.pair 1 2 (none : Option (Fin 12))), 1), (.pos (.nosilent 0 7 1 3), 1),
    (.pos (.sees 0 5 [6, 8, 9, 11]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0538_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [139], [13], [], [1075], [1077], [1081], [3023], [], [], [], [], [2880]]

/-- The masks are those of the entries. -/
theorem base2_0538_leafM_ok : base2_0538_leafM = base2_0538_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base2_0538_plainE : base2_0538.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0538_inj : Function.Injective base2_0538.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0538_ok : Leaf.okPart base2_0538 [] base2_0538_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0538_chunk0 : Leaf.unkPartM base2_0538_leaf base2_0538_leafM (List.take 32 base2_0538_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0538_chunk1 : Leaf.unkPartM base2_0538_leaf base2_0538_leafM (List.take 32 (List.drop 32 base2_0538_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0538_chunk2 : Leaf.unkPartM base2_0538_leaf base2_0538_leafM (List.take 32 (List.drop 64 base2_0538_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0538_chunk3 : Leaf.unkPartM base2_0538_leaf base2_0538_leafM (List.take 32 (List.drop 96 base2_0538_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0538_rest : Leaf.restPart base2_0538 base2_0538_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0538_checked : Leaf.check base2_0538 [] base2_0538_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0538) (ok := base2_0538_leaf) (chunks := [(List.take 32 base2_0538_U), (List.take 32 (List.drop 32 base2_0538_U)), (List.take 32 (List.drop 64 base2_0538_U)), (List.take 32 (List.drop 96 base2_0538_U))]) base2_0538_ok rfl ?_ base2_0538_leafM_ok ?_ base2_0538_rest
  · rw [base2_0538_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0538_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0538_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0538_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0538_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 539. A private group may be empty. -/
def base2_0539 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {4, 5}, {2, 3, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0539_nz : NeZero base2_0539.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0539_U : List (Fin base2_0539.n × Fin base2_0539.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (5 : Fin 13))]

theorem base2_0539_unknowns : base2_0539.unknownList = base2_0539_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0539_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.paircap 5 6), 2), (.pos (.floor {4, 5} [0, 5, 6, 11]), 2), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 9]), 1),
    (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 8, 10]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.pair 1 5 (none : Option (Fin 13))), 1), (.pos (.pair 2 5 (none : Option (Fin 13))), 1), (.pos (.sees 0 2 [3, 7, 9, 12]), 1),
    (.pos (.sees 0 3 [4, 8, 10, 12]), 1), (.pos (.sees 1 5 [6, 11, 12]), 1), (.pos (.sees 2 5 [6, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0539_leafM : List (List ℕ) :=
  [[], [], [], [], [2145], [655], [1303], [], [], [], [], [4744], [5392], [6208], [6208]]

/-- The masks are those of the entries. -/
theorem base2_0539_leafM_ok : base2_0539_leafM = base2_0539_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
theorem base2_0539_plainE : base2_0539.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0539_inj : Function.Injective base2_0539.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0539_ok : Leaf.okPart base2_0539 [] base2_0539_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0539_chunk0 : Leaf.unkPartM base2_0539_leaf base2_0539_leafM (List.take 32 base2_0539_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0539_chunk1 : Leaf.unkPartM base2_0539_leaf base2_0539_leafM (List.take 32 (List.drop 32 base2_0539_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0539_chunk2 : Leaf.unkPartM base2_0539_leaf base2_0539_leafM (List.take 32 (List.drop 64 base2_0539_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0539_chunk3 : Leaf.unkPartM base2_0539_leaf base2_0539_leafM (List.take 32 (List.drop 96 base2_0539_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0539_rest : Leaf.restPart base2_0539 base2_0539_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0539_checked : Leaf.check base2_0539 [] base2_0539_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0539) (ok := base2_0539_leaf) (chunks := [(List.take 32 base2_0539_U), (List.take 32 (List.drop 32 base2_0539_U)), (List.take 32 (List.drop 64 base2_0539_U)), (List.take 32 (List.drop 96 base2_0539_U))]) base2_0539_ok rfl ?_ base2_0539_leafM_ok ?_ base2_0539_rest
  · rw [base2_0539_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0539_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0539_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0539_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0539_chunk3

end Erdos151
