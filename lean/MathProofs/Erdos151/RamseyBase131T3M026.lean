import MathProofs.Erdos151.RamseyClassFast

/-! Representatives 520 to 528 of the count triple (7, 19, 37) at 131 edges.
Every representative is a configuration with one leaf whose certificate the kernel
checks in parts: the entries, the unknowns in chunks (by the values of their positions and
the bit masks of their lists), and the remaining conditions. The unknowns are listed once;
the chunks are cuts of that list. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
representative 520. A private group that is empty is not listed. -/
def base3_0520 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {0, 5}, {2, 4}, {3, 5}, {4, 5}, {0, 1, 2}, {0, 1, 5}],
   [7, 4, 4, 4, 4, 3, 1, 1, 2, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0520_nz : NeZero base3_0520.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0520_U : List (Fin base3_0520.n × Fin base3_0520.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (7 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (7 : Fin 12)), ((2 : Fin 12), (8 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (8 : Fin 12)), ((3 : Fin 12), (9 : Fin 12)), ((3 : Fin 12), (11 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (9 : Fin 12)), ((4 : Fin 12), (10 : Fin 12)), ((4 : Fin 12), (11 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (10 : Fin 12)), ((5 : Fin 12), (11 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (1 : Fin 12)), ((7 : Fin 12), (2 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (11 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (2 : Fin 12)), ((8 : Fin 12), (3 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (7 : Fin 12)), ((8 : Fin 12), (10 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (3 : Fin 12)), ((9 : Fin 12), (4 : Fin 12)), ((9 : Fin 12), (10 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (4 : Fin 12)), ((10 : Fin 12), (5 : Fin 12)), ((10 : Fin 12), (8 : Fin 12)), ((10 : Fin 12), (9 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (3 : Fin 12)), ((11 : Fin 12), (4 : Fin 12)), ((11 : Fin 12), (5 : Fin 12)), ((11 : Fin 12), (7 : Fin 12))]

theorem base3_0520_unknowns : base3_0520.unknownList = base3_0520_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0520_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {2} [0, 3]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 4), 1),
    (.pos (.nosilent 0 7 3 5), 1), (.pos (.sees 0 5 [6, 8, 9, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0520_leafM : List (List ℕ) :=
  [[], [9], [33], [], [], [], [], [2880]]

/-- The masks are those of the entries. -/
theorem base3_0520_leafM_ok : base3_0520_leafM = base3_0520_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0520_plainE : base3_0520.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0520_inj : Function.Injective base3_0520.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0520_ok : Leaf.okPart base3_0520 [] base3_0520_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0520_chunk0 : Leaf.unkPartM base3_0520_leaf base3_0520_leafM (List.take 32 base3_0520_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0520_chunk1 : Leaf.unkPartM base3_0520_leaf base3_0520_leafM (List.take 32 (List.drop 32 base3_0520_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0520_chunk2 : Leaf.unkPartM base3_0520_leaf base3_0520_leafM (List.take 32 (List.drop 64 base3_0520_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0520_rest : Leaf.restPart base3_0520 base3_0520_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0520_checked : Leaf.check base3_0520 [] base3_0520_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0520) (ok := base3_0520_leaf) (chunks := [(List.take 32 base3_0520_U), (List.take 32 (List.drop 32 base3_0520_U)), (List.take 32 (List.drop 64 base3_0520_U))]) base3_0520_ok rfl ?_ base3_0520_leafM_ok ?_ base3_0520_rest
  · rw [base3_0520_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0520_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0520_chunk1
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0520_chunk2

/-- The labels, the sizes of their classes and the ordered edge total of
representative 521. A private group that is empty is not listed. -/
def base3_0521 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {0, 5}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 2}, {0, 1, 5}],
   [7, 4, 4, 4, 4, 3, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0521_nz : NeZero base3_0521.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0521_U : List (Fin base3_0521.n × Fin base3_0521.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (7 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (1 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (8 : Fin 13))]

theorem base3_0521_unknowns : base3_0521.unknownList = base3_0521_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0521_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {2} [0, 3]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 4), 1),
    (.pos (.nosilent 0 8 4 5), 1), (.pos (.sees 0 5 [6, 7, 9, 10, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0521_leafM : List (List ℕ) :=
  [[], [9], [33], [], [], [], [], [5824]]

/-- The masks are those of the entries. -/
theorem base3_0521_leafM_ok : base3_0521_leafM = base3_0521_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0521_plainE : base3_0521.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0521_inj : Function.Injective base3_0521.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0521_ok : Leaf.okPart base3_0521 [] base3_0521_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0521_chunk0 : Leaf.unkPartM base3_0521_leaf base3_0521_leafM (List.take 32 base3_0521_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0521_chunk1 : Leaf.unkPartM base3_0521_leaf base3_0521_leafM (List.take 32 (List.drop 32 base3_0521_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0521_chunk2 : Leaf.unkPartM base3_0521_leaf base3_0521_leafM (List.take 32 (List.drop 64 base3_0521_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_0521_chunk3 : Leaf.unkPartM base3_0521_leaf base3_0521_leafM (List.take 32 (List.drop 96 base3_0521_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0521_rest : Leaf.restPart base3_0521 base3_0521_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0521_checked : Leaf.check base3_0521 [] base3_0521_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0521) (ok := base3_0521_leaf) (chunks := [(List.take 32 base3_0521_U), (List.take 32 (List.drop 32 base3_0521_U)), (List.take 32 (List.drop 64 base3_0521_U)), (List.take 32 (List.drop 96 base3_0521_U))]) base3_0521_ok rfl ?_ base3_0521_leafM_ok ?_ base3_0521_rest
  · rw [base3_0521_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0521_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0521_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0521_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0521_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 522. A private group that is empty is not listed. -/
def base3_0522 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {2, 4}, {2, 5}, {3, 5}, {4, 5}, {0, 1, 2}, {0, 1, 5}],
   [7, 4, 4, 4, 4, 3, 1, 1, 2, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0522_nz : NeZero base3_0522.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0522_U : List (Fin base3_0522.n × Fin base3_0522.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (7 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (7 : Fin 12)), ((2 : Fin 12), (8 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (8 : Fin 12)), ((3 : Fin 12), (9 : Fin 12)), ((3 : Fin 12), (11 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (9 : Fin 12)), ((4 : Fin 12), (10 : Fin 12)), ((4 : Fin 12), (11 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (10 : Fin 12)), ((5 : Fin 12), (11 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (8 : Fin 12)), ((6 : Fin 12), (11 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (1 : Fin 12)), ((7 : Fin 12), (2 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (2 : Fin 12)), ((8 : Fin 12), (3 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (6 : Fin 12)), ((8 : Fin 12), (10 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (3 : Fin 12)), ((9 : Fin 12), (4 : Fin 12)), ((9 : Fin 12), (10 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (4 : Fin 12)), ((10 : Fin 12), (5 : Fin 12)), ((10 : Fin 12), (8 : Fin 12)), ((10 : Fin 12), (9 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (3 : Fin 12)), ((11 : Fin 12), (4 : Fin 12)), ((11 : Fin 12), (5 : Fin 12)), ((11 : Fin 12), (6 : Fin 12))]

theorem base3_0522_unknowns : base3_0522.unknownList = base3_0522_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0522_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 3), 1), (.pos (.floor {4} [0, 5]), 2),
    (.pos (.floor {0, 2} [0, 1, 3]), 1), (.pos (.floor {1, 2} [0, 2, 3]), 1), (.pos (.floor {2, 3} [0, 3, 4]), 1),
    (.pos (.floor {2, 4} [0, 3, 5, 6]), 1), (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 2),
    (.pos (.contact 0 4), 2), (.pos (.nosilent 0 6 3 5), 2), (.pos (.sees 0 5 [7, 8, 9, 11]), 3),
    (.pos (.sees 3 5 [7, 8, 9, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0522_leafM : List (List ℕ) :=
  [[], [], [33], [11], [13], [25], [105], [], [], [], [], [2944], [2944]]

/-- The masks are those of the entries. -/
theorem base3_0522_leafM_ok : base3_0522_leafM = base3_0522_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0522_plainE : base3_0522.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0522_inj : Function.Injective base3_0522.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0522_ok : Leaf.okPart base3_0522 [] base3_0522_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0522_chunk0 : Leaf.unkPartM base3_0522_leaf base3_0522_leafM (List.take 32 base3_0522_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0522_chunk1 : Leaf.unkPartM base3_0522_leaf base3_0522_leafM (List.take 32 (List.drop 32 base3_0522_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0522_chunk2 : Leaf.unkPartM base3_0522_leaf base3_0522_leafM (List.take 32 (List.drop 64 base3_0522_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0522_rest : Leaf.restPart base3_0522 base3_0522_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0522_checked : Leaf.check base3_0522 [] base3_0522_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0522) (ok := base3_0522_leaf) (chunks := [(List.take 32 base3_0522_U), (List.take 32 (List.drop 32 base3_0522_U)), (List.take 32 (List.drop 64 base3_0522_U))]) base3_0522_ok rfl ?_ base3_0522_leafM_ok ?_ base3_0522_rest
  · rw [base3_0522_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0522_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0522_chunk1
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0522_chunk2

/-- The labels, the sizes of their classes and the ordered edge total of
representative 523. A private group that is empty is not listed. -/
def base3_0523 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {2, 4}, {3, 5}, {4, 5}, {0, 1, 2}, {0, 1, 5}],
   [7, 4, 4, 4, 4, 3, 1, 3, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0523_nz : NeZero base3_0523.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0523_U : List (Fin base3_0523.n × Fin base3_0523.n) :=
  [((0 : Fin 11), (0 : Fin 11)), ((0 : Fin 11), (1 : Fin 11)), ((0 : Fin 11), (2 : Fin 11)), ((0 : Fin 11), (3 : Fin 11)), ((0 : Fin 11), (4 : Fin 11)), ((0 : Fin 11), (5 : Fin 11)), ((0 : Fin 11), (6 : Fin 11)), ((0 : Fin 11), (7 : Fin 11)), ((0 : Fin 11), (8 : Fin 11)), ((0 : Fin 11), (9 : Fin 11)), ((0 : Fin 11), (10 : Fin 11)), ((1 : Fin 11), (0 : Fin 11)), ((1 : Fin 11), (2 : Fin 11)), ((1 : Fin 11), (3 : Fin 11)), ((1 : Fin 11), (4 : Fin 11)), ((1 : Fin 11), (5 : Fin 11)), ((1 : Fin 11), (6 : Fin 11)), ((1 : Fin 11), (7 : Fin 11)), ((1 : Fin 11), (8 : Fin 11)), ((2 : Fin 11), (0 : Fin 11)), ((2 : Fin 11), (1 : Fin 11)), ((2 : Fin 11), (3 : Fin 11)), ((2 : Fin 11), (4 : Fin 11)), ((2 : Fin 11), (5 : Fin 11)), ((2 : Fin 11), (6 : Fin 11)), ((2 : Fin 11), (7 : Fin 11)), ((2 : Fin 11), (8 : Fin 11)), ((3 : Fin 11), (0 : Fin 11)), ((3 : Fin 11), (1 : Fin 11)), ((3 : Fin 11), (2 : Fin 11)), ((3 : Fin 11), (4 : Fin 11)), ((3 : Fin 11), (5 : Fin 11)), ((3 : Fin 11), (7 : Fin 11)), ((3 : Fin 11), (8 : Fin 11)), ((3 : Fin 11), (10 : Fin 11)), ((4 : Fin 11), (0 : Fin 11)), ((4 : Fin 11), (1 : Fin 11)), ((4 : Fin 11), (2 : Fin 11)), ((4 : Fin 11), (3 : Fin 11)), ((4 : Fin 11), (5 : Fin 11)), ((4 : Fin 11), (6 : Fin 11)), ((4 : Fin 11), (8 : Fin 11)), ((4 : Fin 11), (9 : Fin 11)), ((4 : Fin 11), (10 : Fin 11)), ((5 : Fin 11), (0 : Fin 11)), ((5 : Fin 11), (1 : Fin 11)), ((5 : Fin 11), (2 : Fin 11)), ((5 : Fin 11), (3 : Fin 11)), ((5 : Fin 11), (4 : Fin 11)), ((5 : Fin 11), (7 : Fin 11)), ((5 : Fin 11), (9 : Fin 11)), ((5 : Fin 11), (10 : Fin 11)), ((6 : Fin 11), (0 : Fin 11)), ((6 : Fin 11), (1 : Fin 11)), ((6 : Fin 11), (2 : Fin 11)), ((6 : Fin 11), (4 : Fin 11)), ((6 : Fin 11), (7 : Fin 11)), ((6 : Fin 11), (10 : Fin 11)), ((7 : Fin 11), (0 : Fin 11)), ((7 : Fin 11), (1 : Fin 11)), ((7 : Fin 11), (2 : Fin 11)), ((7 : Fin 11), (3 : Fin 11)), ((7 : Fin 11), (5 : Fin 11)), ((7 : Fin 11), (6 : Fin 11)), ((7 : Fin 11), (9 : Fin 11)), ((8 : Fin 11), (0 : Fin 11)), ((8 : Fin 11), (1 : Fin 11)), ((8 : Fin 11), (2 : Fin 11)), ((8 : Fin 11), (3 : Fin 11)), ((8 : Fin 11), (4 : Fin 11)), ((8 : Fin 11), (9 : Fin 11)), ((9 : Fin 11), (0 : Fin 11)), ((9 : Fin 11), (4 : Fin 11)), ((9 : Fin 11), (5 : Fin 11)), ((9 : Fin 11), (7 : Fin 11)), ((9 : Fin 11), (8 : Fin 11)), ((10 : Fin 11), (0 : Fin 11)), ((10 : Fin 11), (3 : Fin 11)), ((10 : Fin 11), (4 : Fin 11)), ((10 : Fin 11), (5 : Fin 11)), ((10 : Fin 11), (6 : Fin 11))]

theorem base3_0523_unknowns : base3_0523.unknownList = base3_0523_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0523_leaf : List (Row 11 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 6 3 5), 1), (.pos (.sees 0 5 [7, 8, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0523_leafM : List (List ℕ) :=
  [[], [17], [33], [], [], [], [], [1408]]

/-- The masks are those of the entries. -/
theorem base3_0523_leafM_ok : base3_0523_leafM = base3_0523_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0523_plainE : base3_0523.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0523_inj : Function.Injective base3_0523.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0523_ok : Leaf.okPart base3_0523 [] base3_0523_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0523_chunk0 : Leaf.unkPartM base3_0523_leaf base3_0523_leafM (List.take 32 base3_0523_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0523_chunk1 : Leaf.unkPartM base3_0523_leaf base3_0523_leafM (List.take 32 (List.drop 32 base3_0523_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0523_chunk2 : Leaf.unkPartM base3_0523_leaf base3_0523_leafM (List.take 32 (List.drop 64 base3_0523_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0523_rest : Leaf.restPart base3_0523 base3_0523_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0523_checked : Leaf.check base3_0523 [] base3_0523_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0523) (ok := base3_0523_leaf) (chunks := [(List.take 32 base3_0523_U), (List.take 32 (List.drop 32 base3_0523_U)), (List.take 32 (List.drop 64 base3_0523_U))]) base3_0523_ok rfl ?_ base3_0523_leafM_ok ?_ base3_0523_rest
  · rw [base3_0523_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0523_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0523_chunk1
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0523_chunk2

/-- The labels, the sizes of their classes and the ordered edge total of
representative 524. A private group that is empty is not listed. -/
def base3_0524 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {2, 4}, {3, 5}, {4, 5}, {0, 1, 2}, {0, 1, 5}],
   [7, 4, 4, 4, 4, 3, 1, 2, 3, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0524_nz : NeZero base3_0524.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0524_U : List (Fin base3_0524.n × Fin base3_0524.n) :=
  [((0 : Fin 11), (0 : Fin 11)), ((0 : Fin 11), (1 : Fin 11)), ((0 : Fin 11), (2 : Fin 11)), ((0 : Fin 11), (3 : Fin 11)), ((0 : Fin 11), (4 : Fin 11)), ((0 : Fin 11), (5 : Fin 11)), ((0 : Fin 11), (6 : Fin 11)), ((0 : Fin 11), (7 : Fin 11)), ((0 : Fin 11), (8 : Fin 11)), ((0 : Fin 11), (9 : Fin 11)), ((0 : Fin 11), (10 : Fin 11)), ((1 : Fin 11), (0 : Fin 11)), ((1 : Fin 11), (2 : Fin 11)), ((1 : Fin 11), (3 : Fin 11)), ((1 : Fin 11), (4 : Fin 11)), ((1 : Fin 11), (5 : Fin 11)), ((1 : Fin 11), (6 : Fin 11)), ((1 : Fin 11), (7 : Fin 11)), ((1 : Fin 11), (8 : Fin 11)), ((2 : Fin 11), (0 : Fin 11)), ((2 : Fin 11), (1 : Fin 11)), ((2 : Fin 11), (3 : Fin 11)), ((2 : Fin 11), (4 : Fin 11)), ((2 : Fin 11), (5 : Fin 11)), ((2 : Fin 11), (6 : Fin 11)), ((2 : Fin 11), (7 : Fin 11)), ((2 : Fin 11), (8 : Fin 11)), ((3 : Fin 11), (0 : Fin 11)), ((3 : Fin 11), (1 : Fin 11)), ((3 : Fin 11), (2 : Fin 11)), ((3 : Fin 11), (4 : Fin 11)), ((3 : Fin 11), (5 : Fin 11)), ((3 : Fin 11), (7 : Fin 11)), ((3 : Fin 11), (8 : Fin 11)), ((3 : Fin 11), (10 : Fin 11)), ((4 : Fin 11), (0 : Fin 11)), ((4 : Fin 11), (1 : Fin 11)), ((4 : Fin 11), (2 : Fin 11)), ((4 : Fin 11), (3 : Fin 11)), ((4 : Fin 11), (5 : Fin 11)), ((4 : Fin 11), (6 : Fin 11)), ((4 : Fin 11), (8 : Fin 11)), ((4 : Fin 11), (9 : Fin 11)), ((4 : Fin 11), (10 : Fin 11)), ((5 : Fin 11), (0 : Fin 11)), ((5 : Fin 11), (1 : Fin 11)), ((5 : Fin 11), (2 : Fin 11)), ((5 : Fin 11), (3 : Fin 11)), ((5 : Fin 11), (4 : Fin 11)), ((5 : Fin 11), (7 : Fin 11)), ((5 : Fin 11), (9 : Fin 11)), ((5 : Fin 11), (10 : Fin 11)), ((6 : Fin 11), (0 : Fin 11)), ((6 : Fin 11), (1 : Fin 11)), ((6 : Fin 11), (2 : Fin 11)), ((6 : Fin 11), (4 : Fin 11)), ((6 : Fin 11), (7 : Fin 11)), ((6 : Fin 11), (10 : Fin 11)), ((7 : Fin 11), (0 : Fin 11)), ((7 : Fin 11), (1 : Fin 11)), ((7 : Fin 11), (2 : Fin 11)), ((7 : Fin 11), (3 : Fin 11)), ((7 : Fin 11), (5 : Fin 11)), ((7 : Fin 11), (6 : Fin 11)), ((7 : Fin 11), (9 : Fin 11)), ((8 : Fin 11), (0 : Fin 11)), ((8 : Fin 11), (1 : Fin 11)), ((8 : Fin 11), (2 : Fin 11)), ((8 : Fin 11), (3 : Fin 11)), ((8 : Fin 11), (4 : Fin 11)), ((8 : Fin 11), (9 : Fin 11)), ((9 : Fin 11), (0 : Fin 11)), ((9 : Fin 11), (4 : Fin 11)), ((9 : Fin 11), (5 : Fin 11)), ((9 : Fin 11), (7 : Fin 11)), ((9 : Fin 11), (8 : Fin 11)), ((10 : Fin 11), (0 : Fin 11)), ((10 : Fin 11), (3 : Fin 11)), ((10 : Fin 11), (4 : Fin 11)), ((10 : Fin 11), (5 : Fin 11)), ((10 : Fin 11), (6 : Fin 11))]

theorem base3_0524_unknowns : base3_0524.unknownList = base3_0524_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0524_leaf : List (Row 11 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor (∅ : Finset (Fin 6)) [0]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.contact 0 4), 1), (.pos (.nosilent 0 6 3 5), 1), (.pos (.sees 0 5 [7, 8, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0524_leafM : List (List ℕ) :=
  [[], [1], [33], [], [], [], [], [], [1408]]

/-- The masks are those of the entries. -/
theorem base3_0524_leafM_ok : base3_0524_leafM = base3_0524_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0524_plainE : base3_0524.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0524_inj : Function.Injective base3_0524.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0524_ok : Leaf.okPart base3_0524 [] base3_0524_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0524_chunk0 : Leaf.unkPartM base3_0524_leaf base3_0524_leafM (List.take 32 base3_0524_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0524_chunk1 : Leaf.unkPartM base3_0524_leaf base3_0524_leafM (List.take 32 (List.drop 32 base3_0524_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0524_chunk2 : Leaf.unkPartM base3_0524_leaf base3_0524_leafM (List.take 32 (List.drop 64 base3_0524_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0524_rest : Leaf.restPart base3_0524 base3_0524_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0524_checked : Leaf.check base3_0524 [] base3_0524_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0524) (ok := base3_0524_leaf) (chunks := [(List.take 32 base3_0524_U), (List.take 32 (List.drop 32 base3_0524_U)), (List.take 32 (List.drop 64 base3_0524_U))]) base3_0524_ok rfl ?_ base3_0524_leafM_ok ?_ base3_0524_rest
  · rw [base3_0524_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0524_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0524_chunk1
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0524_chunk2

/-- The labels, the sizes of their classes and the ordered edge total of
representative 525. A private group that is empty is not listed. -/
def base3_0525 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 2}, {0, 1, 5}],
   [7, 4, 4, 4, 4, 3, 2, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0525_nz : NeZero base3_0525.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0525_U : List (Fin base3_0525.n × Fin base3_0525.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (7 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (7 : Fin 12)), ((2 : Fin 12), (8 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (8 : Fin 12)), ((3 : Fin 12), (9 : Fin 12)), ((3 : Fin 12), (11 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (9 : Fin 12)), ((4 : Fin 12), (10 : Fin 12)), ((4 : Fin 12), (11 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (10 : Fin 12)), ((5 : Fin 12), (11 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (1 : Fin 12)), ((7 : Fin 12), (2 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (10 : Fin 12)), ((7 : Fin 12), (11 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (2 : Fin 12)), ((8 : Fin 12), (3 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (10 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (3 : Fin 12)), ((9 : Fin 12), (4 : Fin 12)), ((9 : Fin 12), (10 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (4 : Fin 12)), ((10 : Fin 12), (5 : Fin 12)), ((10 : Fin 12), (7 : Fin 12)), ((10 : Fin 12), (8 : Fin 12)), ((10 : Fin 12), (9 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (3 : Fin 12)), ((11 : Fin 12), (4 : Fin 12)), ((11 : Fin 12), (5 : Fin 12)), ((11 : Fin 12), (7 : Fin 12))]

theorem base3_0525_unknowns : base3_0525.unknownList = base3_0525_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0525_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {0} [0, 1]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1), (.pos (.contact 0 4), 1),
    (.pos (.nosilent 0 7 4 5), 1), (.pos (.sees 0 5 [6, 8, 9, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0525_leafM : List (List ℕ) :=
  [[], [3], [33], [], [], [], [], [2880]]

/-- The masks are those of the entries. -/
theorem base3_0525_leafM_ok : base3_0525_leafM = base3_0525_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0525_plainE : base3_0525.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0525_inj : Function.Injective base3_0525.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0525_ok : Leaf.okPart base3_0525 [] base3_0525_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0525_chunk0 : Leaf.unkPartM base3_0525_leaf base3_0525_leafM (List.take 32 base3_0525_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0525_chunk1 : Leaf.unkPartM base3_0525_leaf base3_0525_leafM (List.take 32 (List.drop 32 base3_0525_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0525_chunk2 : Leaf.unkPartM base3_0525_leaf base3_0525_leafM (List.take 32 (List.drop 64 base3_0525_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0525_rest : Leaf.restPart base3_0525 base3_0525_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0525_checked : Leaf.check base3_0525 [] base3_0525_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0525) (ok := base3_0525_leaf) (chunks := [(List.take 32 base3_0525_U), (List.take 32 (List.drop 32 base3_0525_U)), (List.take 32 (List.drop 64 base3_0525_U))]) base3_0525_ok rfl ?_ base3_0525_leafM_ok ?_ base3_0525_rest
  · rw [base3_0525_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0525_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0525_chunk1
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0525_chunk2

/-- The labels, the sizes of their classes and the ordered edge total of
representative 526. A private group that is empty is not listed. -/
def base3_0526 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 2}, {0, 1, 5}],
   [7, 4, 4, 4, 4, 3, 1, 1, 2, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0526_nz : NeZero base3_0526.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0526_U : List (Fin base3_0526.n × Fin base3_0526.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (7 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (7 : Fin 12)), ((2 : Fin 12), (8 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (8 : Fin 12)), ((3 : Fin 12), (9 : Fin 12)), ((3 : Fin 12), (11 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (9 : Fin 12)), ((4 : Fin 12), (10 : Fin 12)), ((4 : Fin 12), (11 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (10 : Fin 12)), ((5 : Fin 12), (11 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (1 : Fin 12)), ((7 : Fin 12), (2 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (10 : Fin 12)), ((7 : Fin 12), (11 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (2 : Fin 12)), ((8 : Fin 12), (3 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (10 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (3 : Fin 12)), ((9 : Fin 12), (4 : Fin 12)), ((9 : Fin 12), (10 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (4 : Fin 12)), ((10 : Fin 12), (5 : Fin 12)), ((10 : Fin 12), (7 : Fin 12)), ((10 : Fin 12), (8 : Fin 12)), ((10 : Fin 12), (9 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (3 : Fin 12)), ((11 : Fin 12), (4 : Fin 12)), ((11 : Fin 12), (5 : Fin 12)), ((11 : Fin 12), (7 : Fin 12))]

theorem base3_0526_unknowns : base3_0526.unknownList = base3_0526_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0526_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 4), 1), (.pos (.floor {4} [0, 5]), 2),
    (.pos (.floor {0, 3} [0, 1, 4]), 1), (.pos (.floor {1, 3} [0, 2, 4]), 1), (.pos (.floor {2, 3} [0, 3, 4]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 7]), 1), (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 2),
    (.pos (.contact 0 3), 2), (.pos (.nosilent 0 7 4 5), 2), (.pos (.sees 0 5 [6, 8, 9, 11]), 3),
    (.pos (.sees 4 5 [6, 8, 9, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0526_leafM : List (List ℕ) :=
  [[], [], [33], [19], [21], [25], [177], [], [], [], [], [2880], [2880]]

/-- The masks are those of the entries. -/
theorem base3_0526_leafM_ok : base3_0526_leafM = base3_0526_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0526_plainE : base3_0526.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0526_inj : Function.Injective base3_0526.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0526_ok : Leaf.okPart base3_0526 [] base3_0526_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0526_chunk0 : Leaf.unkPartM base3_0526_leaf base3_0526_leafM (List.take 32 base3_0526_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0526_chunk1 : Leaf.unkPartM base3_0526_leaf base3_0526_leafM (List.take 32 (List.drop 32 base3_0526_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0526_chunk2 : Leaf.unkPartM base3_0526_leaf base3_0526_leafM (List.take 32 (List.drop 64 base3_0526_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0526_rest : Leaf.restPart base3_0526 base3_0526_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0526_checked : Leaf.check base3_0526 [] base3_0526_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0526) (ok := base3_0526_leaf) (chunks := [(List.take 32 base3_0526_U), (List.take 32 (List.drop 32 base3_0526_U)), (List.take 32 (List.drop 64 base3_0526_U))]) base3_0526_ok rfl ?_ base3_0526_leafM_ok ?_ base3_0526_rest
  · rw [base3_0526_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0526_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0526_chunk1
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0526_chunk2

/-- The labels, the sizes of their classes and the ordered edge total of
representative 527. A private group that is empty is not listed. -/
def base3_0527 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 2}, {0, 1, 5}],
   [7, 4, 4, 4, 4, 3, 1, 1, 1, 3, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0527_nz : NeZero base3_0527.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0527_U : List (Fin base3_0527.n × Fin base3_0527.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (7 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (7 : Fin 12)), ((2 : Fin 12), (8 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (8 : Fin 12)), ((3 : Fin 12), (9 : Fin 12)), ((3 : Fin 12), (11 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (9 : Fin 12)), ((4 : Fin 12), (10 : Fin 12)), ((4 : Fin 12), (11 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (10 : Fin 12)), ((5 : Fin 12), (11 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (1 : Fin 12)), ((7 : Fin 12), (2 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (10 : Fin 12)), ((7 : Fin 12), (11 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (2 : Fin 12)), ((8 : Fin 12), (3 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (10 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (3 : Fin 12)), ((9 : Fin 12), (4 : Fin 12)), ((9 : Fin 12), (10 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (4 : Fin 12)), ((10 : Fin 12), (5 : Fin 12)), ((10 : Fin 12), (7 : Fin 12)), ((10 : Fin 12), (8 : Fin 12)), ((10 : Fin 12), (9 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (3 : Fin 12)), ((11 : Fin 12), (4 : Fin 12)), ((11 : Fin 12), (5 : Fin 12)), ((11 : Fin 12), (7 : Fin 12))]

theorem base3_0527_unknowns : base3_0527.unknownList = base3_0527_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0527_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 4), 1), (.pos (.floor {4} [0, 5]), 2),
    (.pos (.floor {0, 3} [0, 1, 4]), 1), (.pos (.floor {1, 3} [0, 2, 4]), 1), (.pos (.floor {2, 3} [0, 3, 4]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 7]), 1), (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 2),
    (.pos (.contact 0 3), 2), (.pos (.nosilent 0 7 4 5), 2), (.pos (.sees 0 5 [6, 8, 9, 11]), 3),
    (.pos (.sees 4 5 [6, 8, 9, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0527_leafM : List (List ℕ) :=
  [[], [], [33], [19], [21], [25], [177], [], [], [], [], [2880], [2880]]

/-- The masks are those of the entries. -/
theorem base3_0527_leafM_ok : base3_0527_leafM = base3_0527_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0527_plainE : base3_0527.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0527_inj : Function.Injective base3_0527.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0527_ok : Leaf.okPart base3_0527 [] base3_0527_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0527_chunk0 : Leaf.unkPartM base3_0527_leaf base3_0527_leafM (List.take 32 base3_0527_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0527_chunk1 : Leaf.unkPartM base3_0527_leaf base3_0527_leafM (List.take 32 (List.drop 32 base3_0527_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0527_chunk2 : Leaf.unkPartM base3_0527_leaf base3_0527_leafM (List.take 32 (List.drop 64 base3_0527_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0527_rest : Leaf.restPart base3_0527 base3_0527_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0527_checked : Leaf.check base3_0527 [] base3_0527_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0527) (ok := base3_0527_leaf) (chunks := [(List.take 32 base3_0527_U), (List.take 32 (List.drop 32 base3_0527_U)), (List.take 32 (List.drop 64 base3_0527_U))]) base3_0527_ok rfl ?_ base3_0527_leafM_ok ?_ base3_0527_rest
  · rw [base3_0527_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0527_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0527_chunk1
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0527_chunk2

/-- The labels, the sizes of their classes and the ordered edge total of
representative 528. A private group that is empty is not listed. -/
def base3_0528 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {2, 5}, {3, 5}, {4, 5}, {0, 1, 2}, {0, 1, 5}],
   [7, 4, 4, 4, 4, 3, 1, 2, 3, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0528_nz : NeZero base3_0528.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0528_U : List (Fin base3_0528.n × Fin base3_0528.n) :=
  [((0 : Fin 11), (0 : Fin 11)), ((0 : Fin 11), (1 : Fin 11)), ((0 : Fin 11), (2 : Fin 11)), ((0 : Fin 11), (3 : Fin 11)), ((0 : Fin 11), (4 : Fin 11)), ((0 : Fin 11), (5 : Fin 11)), ((0 : Fin 11), (6 : Fin 11)), ((0 : Fin 11), (7 : Fin 11)), ((0 : Fin 11), (8 : Fin 11)), ((0 : Fin 11), (9 : Fin 11)), ((0 : Fin 11), (10 : Fin 11)), ((1 : Fin 11), (0 : Fin 11)), ((1 : Fin 11), (2 : Fin 11)), ((1 : Fin 11), (3 : Fin 11)), ((1 : Fin 11), (4 : Fin 11)), ((1 : Fin 11), (5 : Fin 11)), ((1 : Fin 11), (6 : Fin 11)), ((1 : Fin 11), (7 : Fin 11)), ((1 : Fin 11), (8 : Fin 11)), ((2 : Fin 11), (0 : Fin 11)), ((2 : Fin 11), (1 : Fin 11)), ((2 : Fin 11), (3 : Fin 11)), ((2 : Fin 11), (4 : Fin 11)), ((2 : Fin 11), (5 : Fin 11)), ((2 : Fin 11), (6 : Fin 11)), ((2 : Fin 11), (7 : Fin 11)), ((2 : Fin 11), (8 : Fin 11)), ((3 : Fin 11), (0 : Fin 11)), ((3 : Fin 11), (1 : Fin 11)), ((3 : Fin 11), (2 : Fin 11)), ((3 : Fin 11), (4 : Fin 11)), ((3 : Fin 11), (5 : Fin 11)), ((3 : Fin 11), (7 : Fin 11)), ((3 : Fin 11), (8 : Fin 11)), ((3 : Fin 11), (10 : Fin 11)), ((4 : Fin 11), (0 : Fin 11)), ((4 : Fin 11), (1 : Fin 11)), ((4 : Fin 11), (2 : Fin 11)), ((4 : Fin 11), (3 : Fin 11)), ((4 : Fin 11), (5 : Fin 11)), ((4 : Fin 11), (6 : Fin 11)), ((4 : Fin 11), (8 : Fin 11)), ((4 : Fin 11), (9 : Fin 11)), ((4 : Fin 11), (10 : Fin 11)), ((5 : Fin 11), (0 : Fin 11)), ((5 : Fin 11), (1 : Fin 11)), ((5 : Fin 11), (2 : Fin 11)), ((5 : Fin 11), (3 : Fin 11)), ((5 : Fin 11), (4 : Fin 11)), ((5 : Fin 11), (6 : Fin 11)), ((5 : Fin 11), (7 : Fin 11)), ((5 : Fin 11), (9 : Fin 11)), ((5 : Fin 11), (10 : Fin 11)), ((6 : Fin 11), (0 : Fin 11)), ((6 : Fin 11), (1 : Fin 11)), ((6 : Fin 11), (2 : Fin 11)), ((6 : Fin 11), (4 : Fin 11)), ((6 : Fin 11), (5 : Fin 11)), ((7 : Fin 11), (0 : Fin 11)), ((7 : Fin 11), (1 : Fin 11)), ((7 : Fin 11), (2 : Fin 11)), ((7 : Fin 11), (3 : Fin 11)), ((7 : Fin 11), (5 : Fin 11)), ((7 : Fin 11), (9 : Fin 11)), ((8 : Fin 11), (0 : Fin 11)), ((8 : Fin 11), (1 : Fin 11)), ((8 : Fin 11), (2 : Fin 11)), ((8 : Fin 11), (3 : Fin 11)), ((8 : Fin 11), (4 : Fin 11)), ((8 : Fin 11), (9 : Fin 11)), ((9 : Fin 11), (0 : Fin 11)), ((9 : Fin 11), (4 : Fin 11)), ((9 : Fin 11), (5 : Fin 11)), ((9 : Fin 11), (7 : Fin 11)), ((9 : Fin 11), (8 : Fin 11)), ((10 : Fin 11), (0 : Fin 11)), ((10 : Fin 11), (3 : Fin 11)), ((10 : Fin 11), (4 : Fin 11)), ((10 : Fin 11), (5 : Fin 11))]

theorem base3_0528_unknowns : base3_0528.unknownList = base3_0528_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0528_leaf : List (Row 11 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.sees 0 5 [6, 7, 8, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0528_leafM : List (List ℕ) :=
  [[], [17], [33], [], [], [], [1472]]

/-- The masks are those of the entries. -/
theorem base3_0528_leafM_ok : base3_0528_leafM = base3_0528_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0528_plainE : base3_0528.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0528_inj : Function.Injective base3_0528.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0528_ok : Leaf.okPart base3_0528 [] base3_0528_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0528_chunk0 : Leaf.unkPartM base3_0528_leaf base3_0528_leafM (List.take 32 base3_0528_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0528_chunk1 : Leaf.unkPartM base3_0528_leaf base3_0528_leafM (List.take 32 (List.drop 32 base3_0528_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0528_chunk2 : Leaf.unkPartM base3_0528_leaf base3_0528_leafM (List.take 32 (List.drop 64 base3_0528_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0528_rest : Leaf.restPart base3_0528 base3_0528_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0528_checked : Leaf.check base3_0528 [] base3_0528_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0528) (ok := base3_0528_leaf) (chunks := [(List.take 32 base3_0528_U), (List.take 32 (List.drop 32 base3_0528_U)), (List.take 32 (List.drop 64 base3_0528_U))]) base3_0528_ok rfl ?_ base3_0528_leafM_ok ?_ base3_0528_rest
  · rw [base3_0528_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0528_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0528_chunk1
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0528_chunk2

end Erdos151
