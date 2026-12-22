import MathProofs.Erdos151.RamseyClassFast

/-! Representatives 4920 to 4939 of the count triple (7, 19, 37) at 131 edges.
Every representative is a configuration with one leaf whose certificate the kernel
checks in parts: the entries, the unknowns in chunks (by the values of their positions and
the bit masks of their lists), and the remaining conditions. The unknowns are listed once;
the chunks are cuts of that list. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4920. A private group that is empty is not listed. -/
def base3_4920 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {2, 4}, {2, 5}, {3, 5}, {4, 5}, {1, 3, 4, 5}],
   [7, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_4920_nz : NeZero base3_4920.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_4920_U : List (Fin base3_4920.n × Fin base3_4920.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base3_4920_unknowns : base3_4920.unknownList = base3_4920_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_4920_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 8]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 1 3), 1), (.pos (.sees 0 5 [6, 10, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_4920_leafM : List (List ℕ) :=
  [[], [17], [33], [], [], [], [], [], [], [], [], [15424]]

/-- The masks are those of the entries. -/
theorem base3_4920_leafM_ok : base3_4920_leafM = base3_4920_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_4920_plainE : base3_4920.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_4920_inj : Function.Injective base3_4920.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_4920_ok : Leaf.okPart base3_4920 [] base3_4920_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_4920_chunk0 : Leaf.unkPartM base3_4920_leaf base3_4920_leafM (List.take 32 base3_4920_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_4920_chunk1 : Leaf.unkPartM base3_4920_leaf base3_4920_leafM (List.take 32 (List.drop 32 base3_4920_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_4920_chunk2 : Leaf.unkPartM base3_4920_leaf base3_4920_leafM (List.take 32 (List.drop 64 base3_4920_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_4920_chunk3 : Leaf.unkPartM base3_4920_leaf base3_4920_leafM (List.take 32 (List.drop 96 base3_4920_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_4920_rest : Leaf.restPart base3_4920 base3_4920_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_4920_checked : Leaf.check base3_4920 [] base3_4920_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_4920) (ok := base3_4920_leaf) (chunks := [(List.take 32 base3_4920_U), (List.take 32 (List.drop 32 base3_4920_U)), (List.take 32 (List.drop 64 base3_4920_U)), (List.take 32 (List.drop 96 base3_4920_U))]) base3_4920_ok rfl ?_ base3_4920_leafM_ok ?_ base3_4920_rest
  · rw [base3_4920_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4920_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4920_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4920_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_4920_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4921. A private group that is empty is not listed. -/
def base3_4921 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {2, 4}, {3, 5}, {4, 5}, {1, 3, 4, 5}],
   [7, 4, 4, 4, 4, 2, 1, 1, 1, 1, 2, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_4921_nz : NeZero base3_4921.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_4921_U : List (Fin base3_4921.n × Fin base3_4921.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (8 : Fin 13))]

theorem base3_4921_unknowns : base3_4921.unknownList = base3_4921_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_4921_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {2} [0, 3]), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 8]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 5), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 1 3), 1), (.pos (.sees 0 5 [6, 10, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_4921_leafM : List (List ℕ) :=
  [[], [9], [17], [], [], [], [], [], [], [], [], [7232]]

/-- The masks are those of the entries. -/
theorem base3_4921_leafM_ok : base3_4921_leafM = base3_4921_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_4921_plainE : base3_4921.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_4921_inj : Function.Injective base3_4921.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_4921_ok : Leaf.okPart base3_4921 [] base3_4921_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_4921_chunk0 : Leaf.unkPartM base3_4921_leaf base3_4921_leafM (List.take 32 base3_4921_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_4921_chunk1 : Leaf.unkPartM base3_4921_leaf base3_4921_leafM (List.take 32 (List.drop 32 base3_4921_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_4921_chunk2 : Leaf.unkPartM base3_4921_leaf base3_4921_leafM (List.take 32 (List.drop 64 base3_4921_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_4921_chunk3 : Leaf.unkPartM base3_4921_leaf base3_4921_leafM (List.take 32 (List.drop 96 base3_4921_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_4921_rest : Leaf.restPart base3_4921 base3_4921_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_4921_checked : Leaf.check base3_4921 [] base3_4921_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_4921) (ok := base3_4921_leaf) (chunks := [(List.take 32 base3_4921_U), (List.take 32 (List.drop 32 base3_4921_U)), (List.take 32 (List.drop 64 base3_4921_U)), (List.take 32 (List.drop 96 base3_4921_U))]) base3_4921_ok rfl ?_ base3_4921_leafM_ok ?_ base3_4921_rest
  · rw [base3_4921_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4921_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4921_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4921_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_4921_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4922. A private group that is empty is not listed. -/
def base3_4922 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {2, 4}, {3, 5}, {4, 5}, {1, 3, 4, 5}],
   [7, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_4922_nz : NeZero base3_4922.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_4922_U : List (Fin base3_4922.n × Fin base3_4922.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (8 : Fin 13))]

theorem base3_4922_unknowns : base3_4922.unknownList = base3_4922_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_4922_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {2} [0, 3]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 8]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 4), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 1 3), 1), (.pos (.sees 0 5 [6, 10, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_4922_leafM : List (List ℕ) :=
  [[], [9], [33], [], [], [], [], [], [], [], [], [7232]]

/-- The masks are those of the entries. -/
theorem base3_4922_leafM_ok : base3_4922_leafM = base3_4922_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_4922_plainE : base3_4922.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_4922_inj : Function.Injective base3_4922.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_4922_ok : Leaf.okPart base3_4922 [] base3_4922_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_4922_chunk0 : Leaf.unkPartM base3_4922_leaf base3_4922_leafM (List.take 32 base3_4922_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_4922_chunk1 : Leaf.unkPartM base3_4922_leaf base3_4922_leafM (List.take 32 (List.drop 32 base3_4922_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_4922_chunk2 : Leaf.unkPartM base3_4922_leaf base3_4922_leafM (List.take 32 (List.drop 64 base3_4922_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_4922_chunk3 : Leaf.unkPartM base3_4922_leaf base3_4922_leafM (List.take 32 (List.drop 96 base3_4922_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_4922_rest : Leaf.restPart base3_4922 base3_4922_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_4922_checked : Leaf.check base3_4922 [] base3_4922_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_4922) (ok := base3_4922_leaf) (chunks := [(List.take 32 base3_4922_U), (List.take 32 (List.drop 32 base3_4922_U)), (List.take 32 (List.drop 64 base3_4922_U)), (List.take 32 (List.drop 96 base3_4922_U))]) base3_4922_ok rfl ?_ base3_4922_leafM_ok ?_ base3_4922_rest
  · rw [base3_4922_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4922_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4922_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4922_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_4922_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4923. A private group that is empty is not listed. -/
def base3_4923 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {2, 5}, {3, 4}, {4, 5}, {1, 3, 4, 5}],
   [7, 4, 4, 4, 4, 2, 1, 1, 1, 2, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_4923_nz : NeZero base3_4923.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_4923_U : List (Fin base3_4923.n × Fin base3_4923.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (8 : Fin 13))]

theorem base3_4923_unknowns : base3_4923.unknownList = base3_4923_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_4923_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 1), 1), (.pos (.cap 3), 1),
    (.pos (.cap 4), 1), (.pos (.paircap 6 8), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 3),
    (.pos (.impossibleFloor {0, 2} [0, 1, 3, 8]), 3), (.pos (.floor {1, 2} [0, 2, 3]), 1), (.pos (.floor {2, 3} [0, 3, 4]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 10]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 3), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 1),
    (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 8]), 1), (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 8, 9]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 2),
    (.pos (.nosilent 0 8 1 3), 1), (.pos (.sees 0 4 [5, 10, 11, 12]), 1), (.pos (.sees 0 5 [6, 9, 11, 12]), 2),
    (.pos (.sees 1 4 [5, 10, 11, 12]), 1), (.pos (.sees 3 4 [5, 10, 11, 12]), 1), (.pos (.sees 4 5 [6, 9, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_4923_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [13], [25], [1073], [], [151], [283], [843], [], [], [], [], [], [7200], [6720], [7200], [7200], [6720]]

/-- The masks are those of the entries. -/
theorem base3_4923_leafM_ok : base3_4923_leafM = base3_4923_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_4923_plainE : base3_4923.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_4923_inj : Function.Injective base3_4923.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_4923_ok : Leaf.okPart base3_4923 [] base3_4923_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_4923_chunk0 : Leaf.unkPartM base3_4923_leaf base3_4923_leafM (List.take 32 base3_4923_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_4923_chunk1 : Leaf.unkPartM base3_4923_leaf base3_4923_leafM (List.take 32 (List.drop 32 base3_4923_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_4923_chunk2 : Leaf.unkPartM base3_4923_leaf base3_4923_leafM (List.take 32 (List.drop 64 base3_4923_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_4923_chunk3 : Leaf.unkPartM base3_4923_leaf base3_4923_leafM (List.take 32 (List.drop 96 base3_4923_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_4923_rest : Leaf.restPart base3_4923 base3_4923_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_4923_checked : Leaf.check base3_4923 [] base3_4923_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_4923) (ok := base3_4923_leaf) (chunks := [(List.take 32 base3_4923_U), (List.take 32 (List.drop 32 base3_4923_U)), (List.take 32 (List.drop 64 base3_4923_U)), (List.take 32 (List.drop 96 base3_4923_U))]) base3_4923_ok rfl ?_ base3_4923_leafM_ok ?_ base3_4923_rest
  · rw [base3_4923_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4923_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4923_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4923_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_4923_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4924. A private group that is empty is not listed. -/
def base3_4924 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {1, 3, 4, 5}],
   [7, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_4924_nz : NeZero base3_4924.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_4924_U : List (Fin base3_4924.n × Fin base3_4924.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base3_4924_unknowns : base3_4924.unknownList = base3_4924_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_4924_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {2} [0, 3]), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 8]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 5), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 1 3), 1), (.pos (.sees 0 5 [6, 9, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_4924_leafM : List (List ℕ) :=
  [[], [9], [17], [], [], [], [], [], [], [], [], [14912]]

/-- The masks are those of the entries. -/
theorem base3_4924_leafM_ok : base3_4924_leafM = base3_4924_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_4924_plainE : base3_4924.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_4924_inj : Function.Injective base3_4924.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_4924_ok : Leaf.okPart base3_4924 [] base3_4924_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_4924_chunk0 : Leaf.unkPartM base3_4924_leaf base3_4924_leafM (List.take 32 base3_4924_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_4924_chunk1 : Leaf.unkPartM base3_4924_leaf base3_4924_leafM (List.take 32 (List.drop 32 base3_4924_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_4924_chunk2 : Leaf.unkPartM base3_4924_leaf base3_4924_leafM (List.take 32 (List.drop 64 base3_4924_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_4924_chunk3 : Leaf.unkPartM base3_4924_leaf base3_4924_leafM (List.take 32 (List.drop 96 base3_4924_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_4924_rest : Leaf.restPart base3_4924 base3_4924_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_4924_checked : Leaf.check base3_4924 [] base3_4924_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_4924) (ok := base3_4924_leaf) (chunks := [(List.take 32 base3_4924_U), (List.take 32 (List.drop 32 base3_4924_U)), (List.take 32 (List.drop 64 base3_4924_U)), (List.take 32 (List.drop 96 base3_4924_U))]) base3_4924_ok rfl ?_ base3_4924_leafM_ok ?_ base3_4924_rest
  · rw [base3_4924_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4924_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4924_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4924_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_4924_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4925. A private group that is empty is not listed. -/
def base3_4925 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {2, 5}, {3, 4}, {4, 5}, {1, 3, 4, 5}],
   [7, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_4925_nz : NeZero base3_4925.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_4925_U : List (Fin base3_4925.n × Fin base3_4925.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (8 : Fin 13))]

theorem base3_4925_unknowns : base3_4925.unknownList = base3_4925_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_4925_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {2} [0, 3]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 8]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 4), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 1 3), 1), (.pos (.sees 0 5 [6, 9, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_4925_leafM : List (List ℕ) :=
  [[], [9], [33], [], [], [], [], [], [], [], [], [6720]]

/-- The masks are those of the entries. -/
theorem base3_4925_leafM_ok : base3_4925_leafM = base3_4925_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_4925_plainE : base3_4925.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_4925_inj : Function.Injective base3_4925.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_4925_ok : Leaf.okPart base3_4925 [] base3_4925_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_4925_chunk0 : Leaf.unkPartM base3_4925_leaf base3_4925_leafM (List.take 32 base3_4925_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_4925_chunk1 : Leaf.unkPartM base3_4925_leaf base3_4925_leafM (List.take 32 (List.drop 32 base3_4925_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_4925_chunk2 : Leaf.unkPartM base3_4925_leaf base3_4925_leafM (List.take 32 (List.drop 64 base3_4925_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_4925_chunk3 : Leaf.unkPartM base3_4925_leaf base3_4925_leafM (List.take 32 (List.drop 96 base3_4925_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_4925_rest : Leaf.restPart base3_4925 base3_4925_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_4925_checked : Leaf.check base3_4925 [] base3_4925_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_4925) (ok := base3_4925_leaf) (chunks := [(List.take 32 base3_4925_U), (List.take 32 (List.drop 32 base3_4925_U)), (List.take 32 (List.drop 64 base3_4925_U)), (List.take 32 (List.drop 96 base3_4925_U))]) base3_4925_ok rfl ?_ base3_4925_leafM_ok ?_ base3_4925_rest
  · rw [base3_4925_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4925_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4925_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4925_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_4925_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4926. A private group that is empty is not listed. -/
def base3_4926 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {2, 5}, {3, 5}, {4, 5}, {1, 3, 4, 5}],
   [7, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_4926_nz : NeZero base3_4926.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_4926_U : List (Fin base3_4926.n × Fin base3_4926.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (8 : Fin 13))]

theorem base3_4926_unknowns : base3_4926.unknownList = base3_4926_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_4926_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {2} [0, 3]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 8]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 4), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 1 3), 1), (.pos (.sees 0 5 [6, 9, 10, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_4926_leafM : List (List ℕ) :=
  [[], [9], [33], [], [], [], [], [], [], [], [], [7744]]

/-- The masks are those of the entries. -/
theorem base3_4926_leafM_ok : base3_4926_leafM = base3_4926_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_4926_plainE : base3_4926.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_4926_inj : Function.Injective base3_4926.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_4926_ok : Leaf.okPart base3_4926 [] base3_4926_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_4926_chunk0 : Leaf.unkPartM base3_4926_leaf base3_4926_leafM (List.take 32 base3_4926_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_4926_chunk1 : Leaf.unkPartM base3_4926_leaf base3_4926_leafM (List.take 32 (List.drop 32 base3_4926_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_4926_chunk2 : Leaf.unkPartM base3_4926_leaf base3_4926_leafM (List.take 32 (List.drop 64 base3_4926_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_4926_chunk3 : Leaf.unkPartM base3_4926_leaf base3_4926_leafM (List.take 32 (List.drop 96 base3_4926_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_4926_rest : Leaf.restPart base3_4926 base3_4926_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_4926_checked : Leaf.check base3_4926 [] base3_4926_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_4926) (ok := base3_4926_leaf) (chunks := [(List.take 32 base3_4926_U), (List.take 32 (List.drop 32 base3_4926_U)), (List.take 32 (List.drop 64 base3_4926_U)), (List.take 32 (List.drop 96 base3_4926_U))]) base3_4926_ok rfl ?_ base3_4926_leafM_ok ?_ base3_4926_rest
  · rw [base3_4926_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4926_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4926_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4926_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_4926_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4927. A private group that is empty is not listed. -/
def base3_4927 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 4}, {1, 4}, {2, 5}, {3, 5}, {4, 5}, {0, 2, 4, 5}],
   [7, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_4927_nz : NeZero base3_4927.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_4927_U : List (Fin base3_4927.n × Fin base3_4927.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14))]

theorem base3_4927_unknowns : base3_4927.unknownList = base3_4927_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_4927_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 1), 2), (.pos (.cap 2), 2),
    (.pos (.cap 7), 1), (.pos (.paircap 5 7), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 3),
    (.pos (.floor {0, 2} [0, 1, 3]), 1), (.pos (.floor {1, 2} [0, 2, 3]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1),
    (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 1), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 8, 9]), 2), (.pos (.contact 0 4), 2),
    (.pos (.contact 0 5), 1), (.pos (.pair 1 4 (none : Option (Fin 14))), 1), (.pos (.pair 2 4 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 5 [6, 10, 11, 12, 13]), 3), (.pos (.sees 1 5 [6, 10, 11, 12, 13]), 2), (.pos (.sees 2 5 [6, 10, 11, 12, 13]), 2),
    (.pos (.sees 7 5 [6, 10, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_4927_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [11], [13], [143], [151], [935], [], [], [], [], [15424], [15424], [15424], [15424]]

/-- The masks are those of the entries. -/
theorem base3_4927_leafM_ok : base3_4927_leafM = base3_4927_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_4927_plainE : base3_4927.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_4927_inj : Function.Injective base3_4927.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_4927_ok : Leaf.okPart base3_4927 [] base3_4927_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_4927_chunk0 : Leaf.unkPartM base3_4927_leaf base3_4927_leafM (List.take 32 base3_4927_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_4927_chunk1 : Leaf.unkPartM base3_4927_leaf base3_4927_leafM (List.take 32 (List.drop 32 base3_4927_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_4927_chunk2 : Leaf.unkPartM base3_4927_leaf base3_4927_leafM (List.take 32 (List.drop 64 base3_4927_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_4927_chunk3 : Leaf.unkPartM base3_4927_leaf base3_4927_leafM (List.take 32 (List.drop 96 base3_4927_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_4927_rest : Leaf.restPart base3_4927 base3_4927_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_4927_checked : Leaf.check base3_4927 [] base3_4927_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_4927) (ok := base3_4927_leaf) (chunks := [(List.take 32 base3_4927_U), (List.take 32 (List.drop 32 base3_4927_U)), (List.take 32 (List.drop 64 base3_4927_U)), (List.take 32 (List.drop 96 base3_4927_U))]) base3_4927_ok rfl ?_ base3_4927_leafM_ok ?_ base3_4927_rest
  · rw [base3_4927_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4927_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4927_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4927_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_4927_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4928. A private group that is empty is not listed. -/
def base3_4928 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 4}, {1, 5}, {2, 3}, {3, 5}, {4, 5}, {0, 2, 4, 5}],
   [7, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_4928_nz : NeZero base3_4928.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_4928_U : List (Fin base3_4928.n × Fin base3_4928.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14))]

theorem base3_4928_unknowns : base3_4928.unknownList = base3_4928_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_4928_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 1), 1), (.pos (.cap 3), 1),
    (.pos (.floor {1} [0, 2]), 2), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 3), (.pos (.floor {0, 4} [0, 1, 5, 8]), 1),
    (.pos (.impossibleFloor {2, 3} [0, 3, 4, 10]), 3), (.pos (.floor {2, 4} [0, 3, 5]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1),
    (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 10]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 3), 1),
    (.pos (.contact 0 4), 2), (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 2),
    (.pos (.nosilent 0 10 3 4), 2), (.pos (.sees 0 5 [6, 9, 11, 12, 13]), 3), (.pos (.sees 1 5 [6, 9, 11, 12, 13]), 1),
    (.pos (.sees 3 5 [6, 9, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_4928_leafM : List (List ℕ) :=
  [[], [], [], [5], [], [291], [], [41], [143], [1051], [], [], [], [], [], [], [14912], [14912], [14912]]

/-- The masks are those of the entries. -/
theorem base3_4928_leafM_ok : base3_4928_leafM = base3_4928_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_4928_plainE : base3_4928.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_4928_inj : Function.Injective base3_4928.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_4928_ok : Leaf.okPart base3_4928 [] base3_4928_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_4928_chunk0 : Leaf.unkPartM base3_4928_leaf base3_4928_leafM (List.take 32 base3_4928_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_4928_chunk1 : Leaf.unkPartM base3_4928_leaf base3_4928_leafM (List.take 32 (List.drop 32 base3_4928_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_4928_chunk2 : Leaf.unkPartM base3_4928_leaf base3_4928_leafM (List.take 32 (List.drop 64 base3_4928_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_4928_chunk3 : Leaf.unkPartM base3_4928_leaf base3_4928_leafM (List.take 32 (List.drop 96 base3_4928_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_4928_rest : Leaf.restPart base3_4928 base3_4928_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_4928_checked : Leaf.check base3_4928 [] base3_4928_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_4928) (ok := base3_4928_leaf) (chunks := [(List.take 32 base3_4928_U), (List.take 32 (List.drop 32 base3_4928_U)), (List.take 32 (List.drop 64 base3_4928_U)), (List.take 32 (List.drop 96 base3_4928_U))]) base3_4928_ok rfl ?_ base3_4928_leafM_ok ?_ base3_4928_rest
  · rw [base3_4928_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4928_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4928_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4928_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_4928_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4929. A private group that is empty is not listed. -/
def base3_4929 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 4}, {1, 5}, {2, 4}, {3, 5}, {4, 5}, {0, 2, 4, 5}],
   [7, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_4929_nz : NeZero base3_4929.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_4929_U : List (Fin base3_4929.n × Fin base3_4929.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14))]

theorem base3_4929_unknowns : base3_4929.unknownList = base3_4929_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_4929_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 3), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {0, 3} [0, 1, 4]), 1), (.pos (.floor {2, 3} [0, 3, 4]), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 8, 10]), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.sees 0 5 [6, 9, 11, 12, 13]), 2),
    (.pos (.sees 1 5 [6, 9, 11, 12, 13]), 1), (.pos (.sees 3 5 [6, 9, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_4929_leafM : List (List ℕ) :=
  [[], [], [], [], [19], [25], [143], [1323], [], [], [], [14912], [14912], [14912]]

/-- The masks are those of the entries. -/
theorem base3_4929_leafM_ok : base3_4929_leafM = base3_4929_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_4929_plainE : base3_4929.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_4929_inj : Function.Injective base3_4929.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_4929_ok : Leaf.okPart base3_4929 [] base3_4929_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_4929_chunk0 : Leaf.unkPartM base3_4929_leaf base3_4929_leafM (List.take 32 base3_4929_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_4929_chunk1 : Leaf.unkPartM base3_4929_leaf base3_4929_leafM (List.take 32 (List.drop 32 base3_4929_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_4929_chunk2 : Leaf.unkPartM base3_4929_leaf base3_4929_leafM (List.take 32 (List.drop 64 base3_4929_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_4929_chunk3 : Leaf.unkPartM base3_4929_leaf base3_4929_leafM (List.take 32 (List.drop 96 base3_4929_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_4929_rest : Leaf.restPart base3_4929 base3_4929_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_4929_checked : Leaf.check base3_4929 [] base3_4929_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_4929) (ok := base3_4929_leaf) (chunks := [(List.take 32 base3_4929_U), (List.take 32 (List.drop 32 base3_4929_U)), (List.take 32 (List.drop 64 base3_4929_U)), (List.take 32 (List.drop 96 base3_4929_U))]) base3_4929_ok rfl ?_ base3_4929_leafM_ok ?_ base3_4929_rest
  · rw [base3_4929_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4929_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4929_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4929_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_4929_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4930. A private group that is empty is not listed. -/
def base3_4930 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 4}, {1, 5}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {0, 2, 4, 5}],
   [7, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_4930_nz : NeZero base3_4930.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_4930_U : List (Fin base3_4930.n × Fin base3_4930.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (4 : Fin 15))]

theorem base3_4930_unknowns : base3_4930.unknownList = base3_4930_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_4930_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 4), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {0, 2} [0, 1, 3]), 1), (.pos (.floor {2, 3} [0, 3, 4]), 1),
    (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 1), (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 8, 11]), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.sees 0 5 [6, 9, 10, 12, 13, 14]), 2),
    (.pos (.sees 1 5 [6, 9, 10, 12, 13, 14]), 1), (.pos (.sees 4 5 [6, 9, 10, 12, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_4930_leafM : List (List ℕ) :=
  [[], [], [], [], [11], [25], [151], [2355], [], [], [], [30272], [30272], [30272]]

/-- The masks are those of the entries. -/
theorem base3_4930_leafM_ok : base3_4930_leafM = base3_4930_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_4930_plainE : base3_4930.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_4930_inj : Function.Injective base3_4930.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_4930_ok : Leaf.okPart base3_4930 [] base3_4930_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_4930_chunk0 : Leaf.unkPartM base3_4930_leaf base3_4930_leafM (List.take 32 base3_4930_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_4930_chunk1 : Leaf.unkPartM base3_4930_leaf base3_4930_leafM (List.take 32 (List.drop 32 base3_4930_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_4930_chunk2 : Leaf.unkPartM base3_4930_leaf base3_4930_leafM (List.take 32 (List.drop 64 base3_4930_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_4930_chunk3 : Leaf.unkPartM base3_4930_leaf base3_4930_leafM (List.take 32 (List.drop 96 base3_4930_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_4930_chunk4 : Leaf.unkPartM base3_4930_leaf base3_4930_leafM (List.take 32 (List.drop 128 base3_4930_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_4930_rest : Leaf.restPart base3_4930 base3_4930_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_4930_checked : Leaf.check base3_4930 [] base3_4930_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_4930) (ok := base3_4930_leaf) (chunks := [(List.take 32 base3_4930_U), (List.take 32 (List.drop 32 base3_4930_U)), (List.take 32 (List.drop 64 base3_4930_U)), (List.take 32 (List.drop 96 base3_4930_U)), (List.take 32 (List.drop 128 base3_4930_U))]) base3_4930_ok rfl ?_ base3_4930_leafM_ok ?_ base3_4930_rest
  · rw [base3_4930_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4930_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4930_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4930_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4930_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_4930_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4931. A private group that is empty is not listed. -/
def base3_4931 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 5}, {1, 4}, {2, 3}, {3, 5}, {4, 5}, {0, 2, 4, 5}],
   [7, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_4931_nz : NeZero base3_4931.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_4931_U : List (Fin base3_4931.n × Fin base3_4931.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14))]

theorem base3_4931_unknowns : base3_4931.unknownList = base3_4931_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_4931_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {0} [0, 1]), 1), (.pos (.floor {1} [0, 2]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {2, 3} [0, 3, 4, 10]), 1), (.pos (.contact 0 3), 1),
    (.pos (.contact 0 4), 1), (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.nosilent 0 10 3 4), 1), (.pos (.sees 0 5 [6, 8, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_4931_leafM : List (List ℕ) :=
  [[], [3], [5], [], [], [], [], [], [], [], [14656]]

/-- The masks are those of the entries. -/
theorem base3_4931_leafM_ok : base3_4931_leafM = base3_4931_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_4931_plainE : base3_4931.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_4931_inj : Function.Injective base3_4931.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_4931_ok : Leaf.okPart base3_4931 [] base3_4931_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_4931_chunk0 : Leaf.unkPartM base3_4931_leaf base3_4931_leafM (List.take 32 base3_4931_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_4931_chunk1 : Leaf.unkPartM base3_4931_leaf base3_4931_leafM (List.take 32 (List.drop 32 base3_4931_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_4931_chunk2 : Leaf.unkPartM base3_4931_leaf base3_4931_leafM (List.take 32 (List.drop 64 base3_4931_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_4931_chunk3 : Leaf.unkPartM base3_4931_leaf base3_4931_leafM (List.take 32 (List.drop 96 base3_4931_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_4931_rest : Leaf.restPart base3_4931 base3_4931_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_4931_checked : Leaf.check base3_4931 [] base3_4931_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_4931) (ok := base3_4931_leaf) (chunks := [(List.take 32 base3_4931_U), (List.take 32 (List.drop 32 base3_4931_U)), (List.take 32 (List.drop 64 base3_4931_U)), (List.take 32 (List.drop 96 base3_4931_U))]) base3_4931_ok rfl ?_ base3_4931_leafM_ok ?_ base3_4931_rest
  · rw [base3_4931_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4931_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4931_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4931_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_4931_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4932. A private group that is empty is not listed. -/
def base3_4932 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 5}, {1, 4}, {2, 4}, {3, 5}, {4, 5}, {0, 2, 4, 5}],
   [7, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_4932_nz : NeZero base3_4932.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_4932_U : List (Fin base3_4932.n × Fin base3_4932.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14))]

theorem base3_4932_unknowns : base3_4932.unknownList = base3_4932_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_4932_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {1, 3} [0, 2, 4]), 1), (.pos (.floor {2, 3} [0, 3, 4]), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9, 10]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.sees 0 5 [6, 8, 11, 12, 13]), 2),
    (.pos (.sees 2 5 [6, 8, 11, 12, 13]), 1), (.pos (.sees 3 5 [6, 8, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_4932_leafM : List (List ℕ) :=
  [[], [], [], [], [21], [25], [143], [1581], [], [], [], [14656], [14656], [14656]]

/-- The masks are those of the entries. -/
theorem base3_4932_leafM_ok : base3_4932_leafM = base3_4932_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_4932_plainE : base3_4932.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_4932_inj : Function.Injective base3_4932.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_4932_ok : Leaf.okPart base3_4932 [] base3_4932_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_4932_chunk0 : Leaf.unkPartM base3_4932_leaf base3_4932_leafM (List.take 32 base3_4932_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_4932_chunk1 : Leaf.unkPartM base3_4932_leaf base3_4932_leafM (List.take 32 (List.drop 32 base3_4932_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_4932_chunk2 : Leaf.unkPartM base3_4932_leaf base3_4932_leafM (List.take 32 (List.drop 64 base3_4932_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_4932_chunk3 : Leaf.unkPartM base3_4932_leaf base3_4932_leafM (List.take 32 (List.drop 96 base3_4932_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_4932_rest : Leaf.restPart base3_4932 base3_4932_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_4932_checked : Leaf.check base3_4932 [] base3_4932_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_4932) (ok := base3_4932_leaf) (chunks := [(List.take 32 base3_4932_U), (List.take 32 (List.drop 32 base3_4932_U)), (List.take 32 (List.drop 64 base3_4932_U)), (List.take 32 (List.drop 96 base3_4932_U))]) base3_4932_ok rfl ?_ base3_4932_leafM_ok ?_ base3_4932_rest
  · rw [base3_4932_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4932_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4932_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4932_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_4932_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4933. A private group that is empty is not listed. -/
def base3_4933 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 5}, {1, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {0, 2, 4, 5}],
   [7, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_4933_nz : NeZero base3_4933.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_4933_U : List (Fin base3_4933.n × Fin base3_4933.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (4 : Fin 15))]

theorem base3_4933_unknowns : base3_4933.unknownList = base3_4933_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_4933_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 1), (.pos (.cap 4), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {1, 2} [0, 2, 3]), 1), (.pos (.floor {2, 3} [0, 3, 4]), 1),
    (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 11]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.sees 0 5 [6, 8, 10, 12, 13, 14]), 2),
    (.pos (.sees 2 5 [6, 8, 10, 12, 13, 14]), 1), (.pos (.sees 4 5 [6, 8, 10, 12, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_4933_leafM : List (List ℕ) :=
  [[], [], [], [], [13], [25], [151], [2613], [], [], [], [30016], [30016], [30016]]

/-- The masks are those of the entries. -/
theorem base3_4933_leafM_ok : base3_4933_leafM = base3_4933_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_4933_plainE : base3_4933.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_4933_inj : Function.Injective base3_4933.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_4933_ok : Leaf.okPart base3_4933 [] base3_4933_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_4933_chunk0 : Leaf.unkPartM base3_4933_leaf base3_4933_leafM (List.take 32 base3_4933_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_4933_chunk1 : Leaf.unkPartM base3_4933_leaf base3_4933_leafM (List.take 32 (List.drop 32 base3_4933_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_4933_chunk2 : Leaf.unkPartM base3_4933_leaf base3_4933_leafM (List.take 32 (List.drop 64 base3_4933_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_4933_chunk3 : Leaf.unkPartM base3_4933_leaf base3_4933_leafM (List.take 32 (List.drop 96 base3_4933_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_4933_chunk4 : Leaf.unkPartM base3_4933_leaf base3_4933_leafM (List.take 32 (List.drop 128 base3_4933_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_4933_rest : Leaf.restPart base3_4933 base3_4933_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_4933_checked : Leaf.check base3_4933 [] base3_4933_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_4933) (ok := base3_4933_leaf) (chunks := [(List.take 32 base3_4933_U), (List.take 32 (List.drop 32 base3_4933_U)), (List.take 32 (List.drop 64 base3_4933_U)), (List.take 32 (List.drop 96 base3_4933_U)), (List.take 32 (List.drop 128 base3_4933_U))]) base3_4933_ok rfl ?_ base3_4933_leafM_ok ?_ base3_4933_rest
  · rw [base3_4933_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4933_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4933_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4933_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4933_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_4933_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4934. A private group that is empty is not listed. -/
def base3_4934 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 5}, {1, 5}, {2, 3}, {3, 4}, {4, 5}, {0, 2, 4, 5}],
   [7, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_4934_nz : NeZero base3_4934.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_4934_U : List (Fin base3_4934.n × Fin base3_4934.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14))]

theorem base3_4934_unknowns : base3_4934.unknownList = base3_4934_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_4934_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 5), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 4), 2), (.pos (.paircap 6 7), 1), (.pos (.floor (∅ : Finset (Fin 6)) [0]), 2),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 5), (.pos (.floor {0, 3} [0, 1, 4]), 1), (.pos (.floor {1, 3} [0, 2, 4]), 1),
    (.pos (.impossibleFloor {2, 3} [0, 3, 4, 10]), 5), (.pos (.floor {3, 4} [0, 4, 5, 11]), 2), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 1),
    (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7, 8, 9]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 10]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 10]), 1),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 2), (.pos (.contact 0 3), 3),
    (.pos (.contact 0 5), 2), (.pos (.nosilent 0 7 1 2), 3), (.pos (.nosilent 0 10 3 4), 3),
    (.pos (.sees 0 4 [5, 11, 12, 13]), 1), (.pos (.sees 0 5 [6, 8, 9, 12, 13]), 4), (.pos (.sees 1 4 [5, 11, 12, 13]), 1),
    (.pos (.sees 2 4 [5, 11, 12, 13]), 1), (.pos (.sees 4 5 [6, 8, 9, 12, 13]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_4934_leafM : List (List ℕ) :=
  [[], [], [], [], [], [1], [], [19], [21], [], [2097], [151], [967], [1051], [1053], [], [], [], [], [], [], [14368], [13120], [14368], [14368], [13120]]

/-- The masks are those of the entries. -/
theorem base3_4934_leafM_ok : base3_4934_leafM = base3_4934_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_4934_plainE : base3_4934.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_4934_inj : Function.Injective base3_4934.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_4934_ok : Leaf.okPart base3_4934 [] base3_4934_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_4934_chunk0 : Leaf.unkPartM base3_4934_leaf base3_4934_leafM (List.take 32 base3_4934_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_4934_chunk1 : Leaf.unkPartM base3_4934_leaf base3_4934_leafM (List.take 32 (List.drop 32 base3_4934_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_4934_chunk2 : Leaf.unkPartM base3_4934_leaf base3_4934_leafM (List.take 32 (List.drop 64 base3_4934_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_4934_chunk3 : Leaf.unkPartM base3_4934_leaf base3_4934_leafM (List.take 32 (List.drop 96 base3_4934_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_4934_rest : Leaf.restPart base3_4934 base3_4934_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_4934_checked : Leaf.check base3_4934 [] base3_4934_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_4934) (ok := base3_4934_leaf) (chunks := [(List.take 32 base3_4934_U), (List.take 32 (List.drop 32 base3_4934_U)), (List.take 32 (List.drop 64 base3_4934_U)), (List.take 32 (List.drop 96 base3_4934_U))]) base3_4934_ok rfl ?_ base3_4934_leafM_ok ?_ base3_4934_rest
  · rw [base3_4934_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4934_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4934_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4934_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_4934_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4935. A private group that is empty is not listed. -/
def base3_4935 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 5}, {1, 5}, {2, 4}, {3, 4}, {3, 5}, {4, 5}, {0, 2, 4, 5}],
   [7, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_4935_nz : NeZero base3_4935.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_4935_U : List (Fin base3_4935.n × Fin base3_4935.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (4 : Fin 15))]

theorem base3_4935_unknowns : base3_4935.unknownList = base3_4935_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_4935_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 5), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 3), 1), (.pos (.cap 4), 1), (.pos (.paircap 6 7), 1),
    (.pos (.paircap 7 12), 1), (.pos (.floor {0} [0, 1]), 2), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 5),
    (.pos (.floor {0, 2} [0, 1, 3]), 1), (.pos (.floor {0, 3} [0, 1, 4]), 1), (.pos (.floor {1, 2} [0, 2, 3]), 1),
    (.pos (.floor {1, 3} [0, 2, 4]), 1), (.pos (.floor {2, 3} [0, 3, 4]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10, 11]), 1), (.pos (.floor {0, 1, 3, 5} [0, 1, 2, 4, 6, 7, 8, 9, 12]), 1), (.pos (.contact 0 2), 2),
    (.pos (.contact 0 3), 1), (.pos (.contact 0 4), 1), (.pos (.contact 0 5), 3),
    (.pos (.nosilent 0 7 1 2), 3), (.pos (.sees 0 4 [5, 10, 11, 13, 14]), 1), (.pos (.sees 0 5 [6, 8, 9, 12, 13, 14]), 4),
    (.pos (.sees 1 4 [5, 10, 11, 13, 14]), 1), (.pos (.sees 2 4 [5, 10, 11, 13, 14]), 1), (.pos (.sees 3 5 [6, 8, 9, 12, 13, 14]), 1),
    (.pos (.sees 13 3 [4, 11, 12]), 1), (.pos (.sees 14 3 [4, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_4935_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [3], [], [11], [19], [13], [21], [25], [143], [3129], [5079], [], [], [], [], [], [27680], [29504], [27680], [27680], [29504], [6160], [6160]]

/-- The masks are those of the entries. -/
theorem base3_4935_leafM_ok : base3_4935_leafM = base3_4935_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_4935_plainE : base3_4935.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_4935_inj : Function.Injective base3_4935.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_4935_ok : Leaf.okPart base3_4935 [] base3_4935_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_4935_chunk0 : Leaf.unkPartM base3_4935_leaf base3_4935_leafM (List.take 32 base3_4935_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_4935_chunk1 : Leaf.unkPartM base3_4935_leaf base3_4935_leafM (List.take 32 (List.drop 32 base3_4935_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_4935_chunk2 : Leaf.unkPartM base3_4935_leaf base3_4935_leafM (List.take 32 (List.drop 64 base3_4935_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_4935_chunk3 : Leaf.unkPartM base3_4935_leaf base3_4935_leafM (List.take 32 (List.drop 96 base3_4935_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_4935_chunk4 : Leaf.unkPartM base3_4935_leaf base3_4935_leafM (List.take 32 (List.drop 128 base3_4935_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_4935_rest : Leaf.restPart base3_4935 base3_4935_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_4935_checked : Leaf.check base3_4935 [] base3_4935_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_4935) (ok := base3_4935_leaf) (chunks := [(List.take 32 base3_4935_U), (List.take 32 (List.drop 32 base3_4935_U)), (List.take 32 (List.drop 64 base3_4935_U)), (List.take 32 (List.drop 96 base3_4935_U)), (List.take 32 (List.drop 128 base3_4935_U))]) base3_4935_ok rfl ?_ base3_4935_leafM_ok ?_ base3_4935_rest
  · rw [base3_4935_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4935_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4935_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4935_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4935_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_4935_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4936. A private group that is empty is not listed. -/
def base3_4936 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 5}, {1, 5}, {2, 5}, {3, 4}, {4, 5}, {0, 2, 4, 5}],
   [7, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_4936_nz : NeZero base3_4936.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_4936_U : List (Fin base3_4936.n × Fin base3_4936.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14))]

theorem base3_4936_unknowns : base3_4936.unknownList = base3_4936_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_4936_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 4 5), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.floor {3, 4} [0, 4, 5, 11]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.sees 0 5 [6, 8, 9, 10, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_4936_leafM : List (List ℕ) :=
  [[], [], [9], [], [2097], [], [], [], [14144]]

/-- The masks are those of the entries. -/
theorem base3_4936_leafM_ok : base3_4936_leafM = base3_4936_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_4936_plainE : base3_4936.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_4936_inj : Function.Injective base3_4936.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_4936_ok : Leaf.okPart base3_4936 [] base3_4936_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_4936_chunk0 : Leaf.unkPartM base3_4936_leaf base3_4936_leafM (List.take 32 base3_4936_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_4936_chunk1 : Leaf.unkPartM base3_4936_leaf base3_4936_leafM (List.take 32 (List.drop 32 base3_4936_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_4936_chunk2 : Leaf.unkPartM base3_4936_leaf base3_4936_leafM (List.take 32 (List.drop 64 base3_4936_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_4936_chunk3 : Leaf.unkPartM base3_4936_leaf base3_4936_leafM (List.take 32 (List.drop 96 base3_4936_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_4936_rest : Leaf.restPart base3_4936 base3_4936_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_4936_checked : Leaf.check base3_4936 [] base3_4936_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_4936) (ok := base3_4936_leaf) (chunks := [(List.take 32 base3_4936_U), (List.take 32 (List.drop 32 base3_4936_U)), (List.take 32 (List.drop 64 base3_4936_U)), (List.take 32 (List.drop 96 base3_4936_U))]) base3_4936_ok rfl ?_ base3_4936_leafM_ok ?_ base3_4936_rest
  · rw [base3_4936_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4936_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4936_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4936_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_4936_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4937. A private group that is empty is not listed. -/
def base3_4937 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 4}, {2, 5}, {3, 5}, {4, 5}, {0, 2, 4, 5}],
   [7, 4, 4, 4, 4, 2, 1, 1, 2, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_4937_nz : NeZero base3_4937.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_4937_U : List (Fin base3_4937.n × Fin base3_4937.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (4 : Fin 13))]

theorem base3_4937_unknowns : base3_4937.unknownList = base3_4937_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_4937_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 2), 2),
    (.pos (.cap 7), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {1, 4} [0, 2, 5, 8]), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 1), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 8]), 1),
    (.pos (.contact 0 3), 1), (.pos (.contact 0 4), 1), (.pos (.pair 2 3 (none : Option (Fin 13))), 1),
    (.pos (.pair 2 4 (none : Option (Fin 13))), 1), (.pos (.sees 0 5 [6, 9, 10, 11, 12]), 2), (.pos (.sees 1 5 [6, 9, 10, 11, 12]), 1),
    (.pos (.sees 2 5 [6, 9, 10, 11, 12]), 2), (.pos (.sees 7 5 [6, 9, 10, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_4937_leafM : List (List ℕ) :=
  [[], [], [], [], [], [293], [143], [151], [423], [], [], [], [], [7744], [7744], [7744], [7744]]

/-- The masks are those of the entries. -/
theorem base3_4937_leafM_ok : base3_4937_leafM = base3_4937_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_4937_plainE : base3_4937.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_4937_inj : Function.Injective base3_4937.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_4937_ok : Leaf.okPart base3_4937 [] base3_4937_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_4937_chunk0 : Leaf.unkPartM base3_4937_leaf base3_4937_leafM (List.take 32 base3_4937_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_4937_chunk1 : Leaf.unkPartM base3_4937_leaf base3_4937_leafM (List.take 32 (List.drop 32 base3_4937_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_4937_chunk2 : Leaf.unkPartM base3_4937_leaf base3_4937_leafM (List.take 32 (List.drop 64 base3_4937_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_4937_chunk3 : Leaf.unkPartM base3_4937_leaf base3_4937_leafM (List.take 32 (List.drop 96 base3_4937_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_4937_rest : Leaf.restPart base3_4937 base3_4937_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_4937_checked : Leaf.check base3_4937 [] base3_4937_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_4937) (ok := base3_4937_leaf) (chunks := [(List.take 32 base3_4937_U), (List.take 32 (List.drop 32 base3_4937_U)), (List.take 32 (List.drop 64 base3_4937_U)), (List.take 32 (List.drop 96 base3_4937_U))]) base3_4937_ok rfl ?_ base3_4937_leafM_ok ?_ base3_4937_rest
  · rw [base3_4937_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4937_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4937_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4937_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_4937_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4938. A private group that is empty is not listed. -/
def base3_4938 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 4}, {1, 5}, {2, 3}, {3, 5}, {4, 5}, {0, 2, 4, 5}],
   [7, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_4938_nz : NeZero base3_4938.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_4938_U : List (Fin base3_4938.n × Fin base3_4938.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14))]

theorem base3_4938_unknowns : base3_4938.unknownList = base3_4938_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_4938_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 1), (.pos (.cap 4), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {1, 4} [0, 2, 5, 8]), 1), (.pos (.impossibleFloor {2, 3} [0, 3, 4, 10]), 2),
    (.pos (.floor {3, 4} [0, 4, 5]), 1), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 10]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.nosilent 0 10 3 4), 1), (.pos (.sees 0 5 [6, 9, 11, 12, 13]), 2), (.pos (.sees 2 5 [6, 9, 11, 12, 13]), 1),
    (.pos (.sees 4 5 [6, 9, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_4938_leafM : List (List ℕ) :=
  [[], [], [], [], [293], [], [49], [151], [1053], [], [], [], [], [14912], [14912], [14912]]

/-- The masks are those of the entries. -/
theorem base3_4938_leafM_ok : base3_4938_leafM = base3_4938_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_4938_plainE : base3_4938.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_4938_inj : Function.Injective base3_4938.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_4938_ok : Leaf.okPart base3_4938 [] base3_4938_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_4938_chunk0 : Leaf.unkPartM base3_4938_leaf base3_4938_leafM (List.take 32 base3_4938_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_4938_chunk1 : Leaf.unkPartM base3_4938_leaf base3_4938_leafM (List.take 32 (List.drop 32 base3_4938_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_4938_chunk2 : Leaf.unkPartM base3_4938_leaf base3_4938_leafM (List.take 32 (List.drop 64 base3_4938_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_4938_chunk3 : Leaf.unkPartM base3_4938_leaf base3_4938_leafM (List.take 32 (List.drop 96 base3_4938_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_4938_rest : Leaf.restPart base3_4938 base3_4938_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_4938_checked : Leaf.check base3_4938 [] base3_4938_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_4938) (ok := base3_4938_leaf) (chunks := [(List.take 32 base3_4938_U), (List.take 32 (List.drop 32 base3_4938_U)), (List.take 32 (List.drop 64 base3_4938_U)), (List.take 32 (List.drop 96 base3_4938_U))]) base3_4938_ok rfl ?_ base3_4938_leafM_ok ?_ base3_4938_rest
  · rw [base3_4938_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4938_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4938_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4938_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_4938_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4939. A private group that is empty is not listed. -/
def base3_4939 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 4}, {1, 5}, {2, 4}, {3, 5}, {4, 5}, {0, 2, 4, 5}],
   [7, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_4939_nz : NeZero base3_4939.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_4939_U : List (Fin base3_4939.n × Fin base3_4939.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14))]

theorem base3_4939_unknowns : base3_4939.unknownList = base3_4939_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_4939_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 13), (.pos (.cap 1), 1), (.pos (.cap 2), 4),
    (.pos (.cap 3), 1), (.pos (.cap 4), 4), (.pos (.cap 5), 1),
    (.pos (.cap 6), 1), (.pos (.cap 12), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 13),
    (.pos (.floor {0, 2} [0, 1, 3]), 1), (.pos (.floor {0, 3} [0, 1, 4]), 1), (.pos (.floor {1, 2} [0, 2, 3]), 3),
    (.pos (.floor {1, 4} [0, 2, 5, 8]), 3), (.pos (.floor {2, 3} [0, 3, 4]), 5), (.pos (.floor {2, 4} [0, 3, 5, 10]), 1),
    (.pos (.floor {3, 5} [0, 4, 6, 11]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 4),
    (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 8, 10]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 11]), 4), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 8, 9, 12]), 1),
    (.pos (.contact 0 1), 7), (.pos (.contact 0 3), 2), (.pos (.contact 0 4), 2),
    (.pos (.contact 0 5), 3), (.pos (.nosilent 0 7 1 2), 8), (.pos (.sees 0 4 [5, 8, 10, 12, 13]), 5),
    (.pos (.sees 0 5 [6, 9, 11, 12, 13]), 8), (.pos (.sees 1 4 [5, 8, 10, 12, 13]), 1), (.pos (.sees 1 5 [6, 9, 11, 12, 13]), 1),
    (.pos (.sees 3 5 [6, 9, 11, 12, 13]), 1), (.pos (.sees 4 4 [5, 8, 10, 12, 13]), 4), (.pos (.sees 5 0 [1, 7, 13]), 1),
    (.pos (.sees 5 3 [4, 11]), 1), (.pos (.sees 6 0 [1, 7, 13]), 1), (.pos (.sees 6 2 [3, 10, 13]), 1),
    (.pos (.sees 12 1 [2, 7, 8, 9]), 1), (.pos (.sees 12 2 [3, 10, 13]), 1), (.pos (.sees 12 3 [4, 11]), 1),
    (.pos (.sees 13 1 [2, 7, 8, 9]), 4)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_4939_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [11], [19], [13], [293], [25], [1065], [2129], [143], [151], [1325], [2645], [4965], [], [], [], [], [], [13600], [14912], [13600], [14912], [14912], [13600], [8322], [2064], [8322], [9224], [900], [9224], [2064], [900]]

/-- The masks are those of the entries. -/
theorem base3_4939_leafM_ok : base3_4939_leafM = base3_4939_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_4939_plainE : base3_4939.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_4939_inj : Function.Injective base3_4939.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_4939_ok : Leaf.okPart base3_4939 [] base3_4939_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_4939_chunk0 : Leaf.unkPartM base3_4939_leaf base3_4939_leafM (List.take 32 base3_4939_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_4939_chunk1 : Leaf.unkPartM base3_4939_leaf base3_4939_leafM (List.take 32 (List.drop 32 base3_4939_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_4939_chunk2 : Leaf.unkPartM base3_4939_leaf base3_4939_leafM (List.take 32 (List.drop 64 base3_4939_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_4939_chunk3 : Leaf.unkPartM base3_4939_leaf base3_4939_leafM (List.take 32 (List.drop 96 base3_4939_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_4939_rest : Leaf.restPart base3_4939 base3_4939_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_4939_checked : Leaf.check base3_4939 [] base3_4939_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_4939) (ok := base3_4939_leaf) (chunks := [(List.take 32 base3_4939_U), (List.take 32 (List.drop 32 base3_4939_U)), (List.take 32 (List.drop 64 base3_4939_U)), (List.take 32 (List.drop 96 base3_4939_U))]) base3_4939_ok rfl ?_ base3_4939_leafM_ok ?_ base3_4939_rest
  · rw [base3_4939_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4939_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4939_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_4939_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_4939_chunk3

end Erdos151
