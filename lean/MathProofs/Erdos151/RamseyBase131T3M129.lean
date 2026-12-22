import MathProofs.Erdos151.RamseyClassFast

/-! Representatives 2580 to 2599 of the count triple (7, 19, 37) at 131 edges.
Every representative is a configuration with one leaf whose certificate the kernel
checks in parts: the entries, the unknowns in chunks (by the values of their positions and
the bit masks of their lists), and the remaining conditions. The unknowns are listed once;
the chunks are cuts of that list. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
representative 2580. A private group that is empty is not listed. -/
def base3_2580 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 4}, {1, 5}, {2, 5}, {3, 5}, {2, 4, 5}],
   [7, 4, 4, 4, 3, 3, 1, 2, 1, 1, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_2580_nz : NeZero base3_2580.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_2580_U : List (Fin base3_2580.n × Fin base3_2580.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (7 : Fin 13))]

theorem base3_2580_unknowns : base3_2580.unknownList = base3_2580_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_2580_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.impossibleFloor {0, 3} [0, 1, 4, 7]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 4), 1), (.pos (.nosilent 0 8 2 5), 1),
    (.pos (.sees 0 5 [6, 9, 10, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_2580_leafM : List (List ℕ) :=
  [[], [17], [33], [], [], [], [], [], [], [7744]]

/-- The masks are those of the entries. -/
theorem base3_2580_leafM_ok : base3_2580_leafM = base3_2580_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_2580_plainE : base3_2580.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_2580_inj : Function.Injective base3_2580.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_2580_ok : Leaf.okPart base3_2580 [] base3_2580_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_2580_chunk0 : Leaf.unkPartM base3_2580_leaf base3_2580_leafM (List.take 32 base3_2580_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_2580_chunk1 : Leaf.unkPartM base3_2580_leaf base3_2580_leafM (List.take 32 (List.drop 32 base3_2580_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_2580_chunk2 : Leaf.unkPartM base3_2580_leaf base3_2580_leafM (List.take 32 (List.drop 64 base3_2580_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_2580_chunk3 : Leaf.unkPartM base3_2580_leaf base3_2580_leafM (List.take 32 (List.drop 96 base3_2580_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_2580_rest : Leaf.restPart base3_2580 base3_2580_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_2580_checked : Leaf.check base3_2580 [] base3_2580_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_2580) (ok := base3_2580_leaf) (chunks := [(List.take 32 base3_2580_U), (List.take 32 (List.drop 32 base3_2580_U)), (List.take 32 (List.drop 64 base3_2580_U)), (List.take 32 (List.drop 96 base3_2580_U))]) base3_2580_ok rfl ?_ base3_2580_leafM_ok ?_ base3_2580_rest
  · rw [base3_2580_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2580_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2580_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2580_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_2580_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 2581. A private group that is empty is not listed. -/
def base3_2581 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 4}, {1, 5}, {3, 5}, {2, 4, 5}],
   [7, 4, 4, 4, 3, 3, 1, 2, 1, 1, 2, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_2581_nz : NeZero base3_2581.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_2581_U : List (Fin base3_2581.n × Fin base3_2581.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((1 : Fin 12), (11 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (7 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((2 : Fin 12), (11 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (8 : Fin 12)), ((3 : Fin 12), (9 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (8 : Fin 12)), ((4 : Fin 12), (9 : Fin 12)), ((4 : Fin 12), (11 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (9 : Fin 12)), ((5 : Fin 12), (10 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (2 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (11 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (3 : Fin 12)), ((8 : Fin 12), (4 : Fin 12)), ((8 : Fin 12), (6 : Fin 12)), ((8 : Fin 12), (7 : Fin 12)), ((8 : Fin 12), (10 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (3 : Fin 12)), ((9 : Fin 12), (4 : Fin 12)), ((9 : Fin 12), (5 : Fin 12)), ((9 : Fin 12), (7 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (5 : Fin 12)), ((10 : Fin 12), (8 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (1 : Fin 12)), ((11 : Fin 12), (2 : Fin 12)), ((11 : Fin 12), (4 : Fin 12)), ((11 : Fin 12), (7 : Fin 12))]

theorem base3_2581_unknowns : base3_2581.unknownList = base3_2581_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_2581_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.impossibleFloor {0, 3} [0, 1, 4, 7]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 4), 1), (.pos (.nosilent 0 8 2 5), 1),
    (.pos (.sees 0 5 [6, 9, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_2581_leafM : List (List ℕ) :=
  [[], [17], [33], [], [], [], [], [], [], [3648]]

/-- The masks are those of the entries. -/
theorem base3_2581_leafM_ok : base3_2581_leafM = base3_2581_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_2581_plainE : base3_2581.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_2581_inj : Function.Injective base3_2581.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_2581_ok : Leaf.okPart base3_2581 [] base3_2581_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_2581_chunk0 : Leaf.unkPartM base3_2581_leaf base3_2581_leafM (List.take 32 base3_2581_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_2581_chunk1 : Leaf.unkPartM base3_2581_leaf base3_2581_leafM (List.take 32 (List.drop 32 base3_2581_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_2581_chunk2 : Leaf.unkPartM base3_2581_leaf base3_2581_leafM (List.take 32 (List.drop 64 base3_2581_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_2581_chunk3 : Leaf.unkPartM base3_2581_leaf base3_2581_leafM (List.take 32 (List.drop 96 base3_2581_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_2581_rest : Leaf.restPart base3_2581 base3_2581_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_2581_checked : Leaf.check base3_2581 [] base3_2581_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_2581) (ok := base3_2581_leaf) (chunks := [(List.take 32 base3_2581_U), (List.take 32 (List.drop 32 base3_2581_U)), (List.take 32 (List.drop 64 base3_2581_U)), (List.take 32 (List.drop 96 base3_2581_U))]) base3_2581_ok rfl ?_ base3_2581_leafM_ok ?_ base3_2581_rest
  · rw [base3_2581_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2581_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2581_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2581_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_2581_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 2582. A private group that is empty is not listed. -/
def base3_2582 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 4}, {1, 5}, {3, 5}, {4, 5}, {2, 4, 5}],
   [7, 4, 4, 4, 3, 3, 1, 2, 1, 1, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_2582_nz : NeZero base3_2582.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_2582_U : List (Fin base3_2582.n × Fin base3_2582.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (7 : Fin 13))]

theorem base3_2582_unknowns : base3_2582.unknownList = base3_2582_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_2582_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.impossibleFloor {0, 3} [0, 1, 4, 7]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 4), 1), (.pos (.nosilent 0 8 2 5), 1),
    (.pos (.sees 0 5 [6, 9, 10, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_2582_leafM : List (List ℕ) :=
  [[], [17], [33], [], [], [], [], [], [], [7744]]

/-- The masks are those of the entries. -/
theorem base3_2582_leafM_ok : base3_2582_leafM = base3_2582_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_2582_plainE : base3_2582.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_2582_inj : Function.Injective base3_2582.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_2582_ok : Leaf.okPart base3_2582 [] base3_2582_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_2582_chunk0 : Leaf.unkPartM base3_2582_leaf base3_2582_leafM (List.take 32 base3_2582_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_2582_chunk1 : Leaf.unkPartM base3_2582_leaf base3_2582_leafM (List.take 32 (List.drop 32 base3_2582_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_2582_chunk2 : Leaf.unkPartM base3_2582_leaf base3_2582_leafM (List.take 32 (List.drop 64 base3_2582_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_2582_chunk3 : Leaf.unkPartM base3_2582_leaf base3_2582_leafM (List.take 32 (List.drop 96 base3_2582_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_2582_rest : Leaf.restPart base3_2582 base3_2582_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_2582_checked : Leaf.check base3_2582 [] base3_2582_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_2582) (ok := base3_2582_leaf) (chunks := [(List.take 32 base3_2582_U), (List.take 32 (List.drop 32 base3_2582_U)), (List.take 32 (List.drop 64 base3_2582_U)), (List.take 32 (List.drop 96 base3_2582_U))]) base3_2582_ok rfl ?_ base3_2582_leafM_ok ?_ base3_2582_rest
  · rw [base3_2582_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2582_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2582_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2582_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_2582_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 2583. A private group that is empty is not listed. -/
def base3_2583 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 5}, {2, 5}, {3, 4}, {1, 4, 5}],
   [7, 4, 4, 4, 3, 3, 1, 2, 1, 2, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_2583_nz : NeZero base3_2583.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_2583_U : List (Fin base3_2583.n × Fin base3_2583.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((1 : Fin 12), (11 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (7 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (8 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (11 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (8 : Fin 12)), ((4 : Fin 12), (9 : Fin 12)), ((4 : Fin 12), (11 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (9 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (10 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (2 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (11 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (3 : Fin 12)), ((8 : Fin 12), (4 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (7 : Fin 12)), ((8 : Fin 12), (10 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (4 : Fin 12)), ((9 : Fin 12), (5 : Fin 12)), ((9 : Fin 12), (7 : Fin 12)), ((9 : Fin 12), (10 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (6 : Fin 12)), ((10 : Fin 12), (8 : Fin 12)), ((10 : Fin 12), (9 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (1 : Fin 12)), ((11 : Fin 12), (3 : Fin 12)), ((11 : Fin 12), (4 : Fin 12)), ((11 : Fin 12), (7 : Fin 12))]

theorem base3_2583_unknowns : base3_2583.unknownList = base3_2583_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_2583_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 4), 2),
    (.pos (.cap 7), 1), (.pos (.impossibleFloor {0, 3} [0, 1, 4, 7]), 2), (.pos (.floor {3, 4} [0, 4, 5, 10]), 1),
    (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7]), 1), (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 7, 10]), 1),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1), (.pos (.pair 2 4 (none : Option (Fin 12))), 1),
    (.pos (.pair 3 4 (none : Option (Fin 12))), 1), (.pos (.sees 0 5 [6, 8, 9, 11]), 2), (.pos (.sees 1 5 [6, 8, 9, 11]), 1),
    (.pos (.sees 4 5 [6, 8, 9, 11]), 2), (.pos (.sees 7 5 [6, 8, 9, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_2583_leafM : List (List ℕ) :=
  [[], [], [], [], [], [1073], [151], [155], [1203], [], [], [], [], [2880], [2880], [2880], [2880]]

/-- The masks are those of the entries. -/
theorem base3_2583_leafM_ok : base3_2583_leafM = base3_2583_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_2583_plainE : base3_2583.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_2583_inj : Function.Injective base3_2583.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_2583_ok : Leaf.okPart base3_2583 [] base3_2583_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_2583_chunk0 : Leaf.unkPartM base3_2583_leaf base3_2583_leafM (List.take 32 base3_2583_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_2583_chunk1 : Leaf.unkPartM base3_2583_leaf base3_2583_leafM (List.take 32 (List.drop 32 base3_2583_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_2583_chunk2 : Leaf.unkPartM base3_2583_leaf base3_2583_leafM (List.take 32 (List.drop 64 base3_2583_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_2583_chunk3 : Leaf.unkPartM base3_2583_leaf base3_2583_leafM (List.take 32 (List.drop 96 base3_2583_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_2583_rest : Leaf.restPart base3_2583 base3_2583_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_2583_checked : Leaf.check base3_2583 [] base3_2583_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_2583) (ok := base3_2583_leaf) (chunks := [(List.take 32 base3_2583_U), (List.take 32 (List.drop 32 base3_2583_U)), (List.take 32 (List.drop 64 base3_2583_U)), (List.take 32 (List.drop 96 base3_2583_U))]) base3_2583_ok rfl ?_ base3_2583_leafM_ok ?_ base3_2583_rest
  · rw [base3_2583_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2583_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2583_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2583_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_2583_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 2584. A private group that is empty is not listed. -/
def base3_2584 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {2, 5}, {3, 4}, {1, 4, 5}],
   [7, 4, 4, 4, 3, 3, 1, 2, 3, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_2584_nz : NeZero base3_2584.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_2584_U : List (Fin base3_2584.n × Fin base3_2584.n) :=
  [((0 : Fin 11), (0 : Fin 11)), ((0 : Fin 11), (1 : Fin 11)), ((0 : Fin 11), (2 : Fin 11)), ((0 : Fin 11), (3 : Fin 11)), ((0 : Fin 11), (4 : Fin 11)), ((0 : Fin 11), (5 : Fin 11)), ((0 : Fin 11), (6 : Fin 11)), ((0 : Fin 11), (7 : Fin 11)), ((0 : Fin 11), (8 : Fin 11)), ((0 : Fin 11), (9 : Fin 11)), ((0 : Fin 11), (10 : Fin 11)), ((1 : Fin 11), (0 : Fin 11)), ((1 : Fin 11), (2 : Fin 11)), ((1 : Fin 11), (3 : Fin 11)), ((1 : Fin 11), (4 : Fin 11)), ((1 : Fin 11), (5 : Fin 11)), ((1 : Fin 11), (6 : Fin 11)), ((1 : Fin 11), (8 : Fin 11)), ((1 : Fin 11), (9 : Fin 11)), ((1 : Fin 11), (10 : Fin 11)), ((2 : Fin 11), (0 : Fin 11)), ((2 : Fin 11), (1 : Fin 11)), ((2 : Fin 11), (3 : Fin 11)), ((2 : Fin 11), (4 : Fin 11)), ((2 : Fin 11), (5 : Fin 11)), ((2 : Fin 11), (6 : Fin 11)), ((2 : Fin 11), (7 : Fin 11)), ((2 : Fin 11), (8 : Fin 11)), ((2 : Fin 11), (9 : Fin 11)), ((3 : Fin 11), (0 : Fin 11)), ((3 : Fin 11), (1 : Fin 11)), ((3 : Fin 11), (2 : Fin 11)), ((3 : Fin 11), (4 : Fin 11)), ((3 : Fin 11), (5 : Fin 11)), ((3 : Fin 11), (6 : Fin 11)), ((3 : Fin 11), (7 : Fin 11)), ((3 : Fin 11), (9 : Fin 11)), ((3 : Fin 11), (10 : Fin 11)), ((4 : Fin 11), (0 : Fin 11)), ((4 : Fin 11), (1 : Fin 11)), ((4 : Fin 11), (2 : Fin 11)), ((4 : Fin 11), (3 : Fin 11)), ((4 : Fin 11), (5 : Fin 11)), ((4 : Fin 11), (6 : Fin 11)), ((4 : Fin 11), (8 : Fin 11)), ((4 : Fin 11), (10 : Fin 11)), ((5 : Fin 11), (0 : Fin 11)), ((5 : Fin 11), (1 : Fin 11)), ((5 : Fin 11), (2 : Fin 11)), ((5 : Fin 11), (3 : Fin 11)), ((5 : Fin 11), (4 : Fin 11)), ((5 : Fin 11), (6 : Fin 11)), ((5 : Fin 11), (7 : Fin 11)), ((5 : Fin 11), (8 : Fin 11)), ((6 : Fin 11), (0 : Fin 11)), ((6 : Fin 11), (1 : Fin 11)), ((6 : Fin 11), (2 : Fin 11)), ((6 : Fin 11), (3 : Fin 11)), ((6 : Fin 11), (4 : Fin 11)), ((6 : Fin 11), (5 : Fin 11)), ((6 : Fin 11), (7 : Fin 11)), ((6 : Fin 11), (9 : Fin 11)), ((7 : Fin 11), (0 : Fin 11)), ((7 : Fin 11), (2 : Fin 11)), ((7 : Fin 11), (3 : Fin 11)), ((7 : Fin 11), (5 : Fin 11)), ((7 : Fin 11), (6 : Fin 11)), ((7 : Fin 11), (8 : Fin 11)), ((7 : Fin 11), (10 : Fin 11)), ((8 : Fin 11), (0 : Fin 11)), ((8 : Fin 11), (1 : Fin 11)), ((8 : Fin 11), (2 : Fin 11)), ((8 : Fin 11), (4 : Fin 11)), ((8 : Fin 11), (5 : Fin 11)), ((8 : Fin 11), (7 : Fin 11)), ((8 : Fin 11), (9 : Fin 11)), ((9 : Fin 11), (0 : Fin 11)), ((9 : Fin 11), (1 : Fin 11)), ((9 : Fin 11), (2 : Fin 11)), ((9 : Fin 11), (3 : Fin 11)), ((9 : Fin 11), (6 : Fin 11)), ((9 : Fin 11), (8 : Fin 11)), ((10 : Fin 11), (0 : Fin 11)), ((10 : Fin 11), (1 : Fin 11)), ((10 : Fin 11), (3 : Fin 11)), ((10 : Fin 11), (4 : Fin 11)), ((10 : Fin 11), (7 : Fin 11))]

theorem base3_2584_unknowns : base3_2584.unknownList = base3_2584_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_2584_leaf : List (Row 11 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 4), 2),
    (.pos (.cap 7), 1), (.pos (.impossibleFloor {0, 3} [0, 1, 4, 7]), 2), (.pos (.floor {3, 4} [0, 4, 5, 9]), 1),
    (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7]), 1), (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 7, 9]), 1),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1), (.pos (.pair 2 4 (none : Option (Fin 11))), 1),
    (.pos (.pair 3 4 (none : Option (Fin 11))), 1), (.pos (.sees 0 5 [6, 8, 10]), 2), (.pos (.sees 1 5 [6, 8, 10]), 1),
    (.pos (.sees 4 5 [6, 8, 10]), 2), (.pos (.sees 7 5 [6, 8, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_2584_leafM : List (List ℕ) :=
  [[], [], [], [], [], [561], [151], [155], [691], [], [], [], [], [1344], [1344], [1344], [1344]]

/-- The masks are those of the entries. -/
theorem base3_2584_leafM_ok : base3_2584_leafM = base3_2584_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_2584_plainE : base3_2584.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_2584_inj : Function.Injective base3_2584.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_2584_ok : Leaf.okPart base3_2584 [] base3_2584_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_2584_chunk0 : Leaf.unkPartM base3_2584_leaf base3_2584_leafM (List.take 32 base3_2584_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_2584_chunk1 : Leaf.unkPartM base3_2584_leaf base3_2584_leafM (List.take 32 (List.drop 32 base3_2584_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_2584_chunk2 : Leaf.unkPartM base3_2584_leaf base3_2584_leafM (List.take 32 (List.drop 64 base3_2584_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_2584_rest : Leaf.restPart base3_2584 base3_2584_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_2584_checked : Leaf.check base3_2584 [] base3_2584_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_2584) (ok := base3_2584_leaf) (chunks := [(List.take 32 base3_2584_U), (List.take 32 (List.drop 32 base3_2584_U)), (List.take 32 (List.drop 64 base3_2584_U))]) base3_2584_ok rfl ?_ base3_2584_leafM_ok ?_ base3_2584_rest
  · rw [base3_2584_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2584_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2584_chunk1
    rcases List.mem_singleton.mp hc with rfl
    exact base3_2584_chunk2

/-- The labels, the sizes of their classes and the ordered edge total of
representative 2585. A private group that is empty is not listed. -/
def base3_2585 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {2, 5}, {3, 4}, {3, 5}, {1, 4, 5}],
   [7, 4, 4, 4, 3, 3, 1, 2, 2, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_2585_nz : NeZero base3_2585.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_2585_U : List (Fin base3_2585.n × Fin base3_2585.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((1 : Fin 12), (11 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (7 : Fin 12)), ((2 : Fin 12), (8 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (9 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (11 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (8 : Fin 12)), ((4 : Fin 12), (11 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (10 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (2 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (11 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (2 : Fin 12)), ((8 : Fin 12), (4 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (7 : Fin 12)), ((8 : Fin 12), (9 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (3 : Fin 12)), ((9 : Fin 12), (6 : Fin 12)), ((9 : Fin 12), (8 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (5 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (1 : Fin 12)), ((11 : Fin 12), (3 : Fin 12)), ((11 : Fin 12), (4 : Fin 12)), ((11 : Fin 12), (7 : Fin 12))]

theorem base3_2585_unknowns : base3_2585.unknownList = base3_2585_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_2585_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 4), 2),
    (.pos (.cap 7), 1), (.pos (.impossibleFloor {0, 3} [0, 1, 4, 7]), 2), (.pos (.floor {3, 4} [0, 4, 5, 9]), 1),
    (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7]), 1), (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 7, 9]), 1),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1), (.pos (.pair 2 4 (none : Option (Fin 12))), 1),
    (.pos (.pair 3 4 (none : Option (Fin 12))), 1), (.pos (.sees 0 5 [6, 8, 10, 11]), 2), (.pos (.sees 1 5 [6, 8, 10, 11]), 1),
    (.pos (.sees 4 5 [6, 8, 10, 11]), 2), (.pos (.sees 7 5 [6, 8, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_2585_leafM : List (List ℕ) :=
  [[], [], [], [], [], [561], [151], [155], [691], [], [], [], [], [3392], [3392], [3392], [3392]]

/-- The masks are those of the entries. -/
theorem base3_2585_leafM_ok : base3_2585_leafM = base3_2585_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_2585_plainE : base3_2585.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_2585_inj : Function.Injective base3_2585.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_2585_ok : Leaf.okPart base3_2585 [] base3_2585_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_2585_chunk0 : Leaf.unkPartM base3_2585_leaf base3_2585_leafM (List.take 32 base3_2585_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_2585_chunk1 : Leaf.unkPartM base3_2585_leaf base3_2585_leafM (List.take 32 (List.drop 32 base3_2585_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_2585_chunk2 : Leaf.unkPartM base3_2585_leaf base3_2585_leafM (List.take 32 (List.drop 64 base3_2585_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_2585_chunk3 : Leaf.unkPartM base3_2585_leaf base3_2585_leafM (List.take 32 (List.drop 96 base3_2585_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_2585_rest : Leaf.restPart base3_2585 base3_2585_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_2585_checked : Leaf.check base3_2585 [] base3_2585_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_2585) (ok := base3_2585_leaf) (chunks := [(List.take 32 base3_2585_U), (List.take 32 (List.drop 32 base3_2585_U)), (List.take 32 (List.drop 64 base3_2585_U)), (List.take 32 (List.drop 96 base3_2585_U))]) base3_2585_ok rfl ?_ base3_2585_leafM_ok ?_ base3_2585_rest
  · rw [base3_2585_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2585_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2585_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2585_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_2585_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 2586. A private group that is empty is not listed. -/
def base3_2586 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {2, 5}, {3, 4}, {4, 5}, {1, 4, 5}],
   [7, 4, 4, 4, 3, 3, 1, 2, 2, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_2586_nz : NeZero base3_2586.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_2586_U : List (Fin base3_2586.n × Fin base3_2586.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((1 : Fin 12), (11 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (7 : Fin 12)), ((2 : Fin 12), (8 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (9 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (11 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (8 : Fin 12)), ((4 : Fin 12), (10 : Fin 12)), ((4 : Fin 12), (11 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (2 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (10 : Fin 12)), ((7 : Fin 12), (11 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (2 : Fin 12)), ((8 : Fin 12), (4 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (7 : Fin 12)), ((8 : Fin 12), (9 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (3 : Fin 12)), ((9 : Fin 12), (6 : Fin 12)), ((9 : Fin 12), (8 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (4 : Fin 12)), ((10 : Fin 12), (7 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (1 : Fin 12)), ((11 : Fin 12), (3 : Fin 12)), ((11 : Fin 12), (4 : Fin 12)), ((11 : Fin 12), (7 : Fin 12))]

theorem base3_2586_unknowns : base3_2586.unknownList = base3_2586_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_2586_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 4), 2),
    (.pos (.cap 7), 1), (.pos (.impossibleFloor {0, 3} [0, 1, 4, 7]), 2), (.pos (.floor {3, 4} [0, 4, 5, 9]), 1),
    (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7]), 1), (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 7, 9]), 1),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1), (.pos (.pair 2 4 (none : Option (Fin 12))), 1),
    (.pos (.pair 3 4 (none : Option (Fin 12))), 1), (.pos (.sees 0 5 [6, 8, 10, 11]), 2), (.pos (.sees 4 5 [6, 8, 10, 11]), 2),
    (.pos (.sees 6 0 [1, 7]), 1), (.pos (.sees 8 0 [1, 7]), 1), (.pos (.sees 10 0 [1, 7]), 1),
    (.pos (.sees 11 0 [1, 7]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_2586_leafM : List (List ℕ) :=
  [[], [], [], [], [], [561], [151], [155], [691], [], [], [], [], [3392], [3392], [130], [130], [130], [130]]

/-- The masks are those of the entries. -/
theorem base3_2586_leafM_ok : base3_2586_leafM = base3_2586_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_2586_plainE : base3_2586.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_2586_inj : Function.Injective base3_2586.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_2586_ok : Leaf.okPart base3_2586 [] base3_2586_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_2586_chunk0 : Leaf.unkPartM base3_2586_leaf base3_2586_leafM (List.take 32 base3_2586_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_2586_chunk1 : Leaf.unkPartM base3_2586_leaf base3_2586_leafM (List.take 32 (List.drop 32 base3_2586_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_2586_chunk2 : Leaf.unkPartM base3_2586_leaf base3_2586_leafM (List.take 32 (List.drop 64 base3_2586_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_2586_chunk3 : Leaf.unkPartM base3_2586_leaf base3_2586_leafM (List.take 32 (List.drop 96 base3_2586_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_2586_rest : Leaf.restPart base3_2586 base3_2586_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_2586_checked : Leaf.check base3_2586 [] base3_2586_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_2586) (ok := base3_2586_leaf) (chunks := [(List.take 32 base3_2586_U), (List.take 32 (List.drop 32 base3_2586_U)), (List.take 32 (List.drop 64 base3_2586_U)), (List.take 32 (List.drop 96 base3_2586_U))]) base3_2586_ok rfl ?_ base3_2586_leafM_ok ?_ base3_2586_rest
  · rw [base3_2586_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2586_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2586_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2586_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_2586_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 2587. A private group that is empty is not listed. -/
def base3_2587 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {2, 5}, {3, 5}, {4, 5}, {1, 4, 5}],
   [7, 4, 4, 4, 3, 3, 1, 2, 2, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_2587_nz : NeZero base3_2587.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_2587_U : List (Fin base3_2587.n × Fin base3_2587.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((1 : Fin 12), (11 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (7 : Fin 12)), ((2 : Fin 12), (8 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (9 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (11 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (8 : Fin 12)), ((4 : Fin 12), (10 : Fin 12)), ((4 : Fin 12), (11 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (9 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (2 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (10 : Fin 12)), ((7 : Fin 12), (11 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (2 : Fin 12)), ((8 : Fin 12), (4 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (7 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (3 : Fin 12)), ((9 : Fin 12), (5 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (4 : Fin 12)), ((10 : Fin 12), (7 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (1 : Fin 12)), ((11 : Fin 12), (3 : Fin 12)), ((11 : Fin 12), (4 : Fin 12)), ((11 : Fin 12), (7 : Fin 12))]

theorem base3_2587_unknowns : base3_2587.unknownList = base3_2587_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_2587_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.impossibleFloor {0, 3} [0, 1, 4, 7]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 4), 1), (.pos (.sees 0 5 [6, 8, 9, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_2587_leafM : List (List ℕ) :=
  [[], [17], [33], [], [], [], [], [], [3904]]

/-- The masks are those of the entries. -/
theorem base3_2587_leafM_ok : base3_2587_leafM = base3_2587_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_2587_plainE : base3_2587.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_2587_inj : Function.Injective base3_2587.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_2587_ok : Leaf.okPart base3_2587 [] base3_2587_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_2587_chunk0 : Leaf.unkPartM base3_2587_leaf base3_2587_leafM (List.take 32 base3_2587_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_2587_chunk1 : Leaf.unkPartM base3_2587_leaf base3_2587_leafM (List.take 32 (List.drop 32 base3_2587_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_2587_chunk2 : Leaf.unkPartM base3_2587_leaf base3_2587_leafM (List.take 32 (List.drop 64 base3_2587_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_2587_chunk3 : Leaf.unkPartM base3_2587_leaf base3_2587_leafM (List.take 32 (List.drop 96 base3_2587_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_2587_rest : Leaf.restPart base3_2587 base3_2587_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_2587_checked : Leaf.check base3_2587 [] base3_2587_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_2587) (ok := base3_2587_leaf) (chunks := [(List.take 32 base3_2587_U), (List.take 32 (List.drop 32 base3_2587_U)), (List.take 32 (List.drop 64 base3_2587_U)), (List.take 32 (List.drop 96 base3_2587_U))]) base3_2587_ok rfl ?_ base3_2587_leafM_ok ?_ base3_2587_rest
  · rw [base3_2587_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2587_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2587_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2587_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_2587_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 2588. A private group that is empty is not listed. -/
def base3_2588 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 4}, {1, 5}, {2, 4}, {2, 5}, {4, 5}, {0, 3, 5}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_2588_nz : NeZero base3_2588.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_2588_U : List (Fin base3_2588.n × Fin base3_2588.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (10 : Fin 14))]

theorem base3_2588_unknowns : base3_2588.unknownList = base3_2588_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_2588_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 5), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.floor {1, 4} [0, 2, 5, 8]), 1), (.pos (.floor {2, 4} [0, 3, 5, 10]), 1), (.pos (.floor {3, 4} [0, 4, 5]), 1),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 7 1 4), 2), (.pos (.pair 1 5 (none : Option (Fin 14))), 1), (.pos (.nosilent 0 8 2 5), 1),
    (.pos (.nosilent 0 10 3 5), 1), (.pos (.sees 0 5 [6, 9, 11, 12, 13]), 2), (.pos (.sees 5 5 [6, 9, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_2588_leafM : List (List ℕ) :=
  [[], [], [17], [293], [1065], [49], [], [], [], [], [], [], [], [14912], [14912]]

/-- The masks are those of the entries. -/
theorem base3_2588_leafM_ok : base3_2588_leafM = base3_2588_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_2588_plainE : base3_2588.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_2588_inj : Function.Injective base3_2588.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_2588_ok : Leaf.okPart base3_2588 [] base3_2588_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_2588_chunk0 : Leaf.unkPartM base3_2588_leaf base3_2588_leafM (List.take 32 base3_2588_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_2588_chunk1 : Leaf.unkPartM base3_2588_leaf base3_2588_leafM (List.take 32 (List.drop 32 base3_2588_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_2588_chunk2 : Leaf.unkPartM base3_2588_leaf base3_2588_leafM (List.take 32 (List.drop 64 base3_2588_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_2588_chunk3 : Leaf.unkPartM base3_2588_leaf base3_2588_leafM (List.take 32 (List.drop 96 base3_2588_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_2588_chunk4 : Leaf.unkPartM base3_2588_leaf base3_2588_leafM (List.take 32 (List.drop 128 base3_2588_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_2588_rest : Leaf.restPart base3_2588 base3_2588_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_2588_checked : Leaf.check base3_2588 [] base3_2588_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_2588) (ok := base3_2588_leaf) (chunks := [(List.take 32 base3_2588_U), (List.take 32 (List.drop 32 base3_2588_U)), (List.take 32 (List.drop 64 base3_2588_U)), (List.take 32 (List.drop 96 base3_2588_U)), (List.take 32 (List.drop 128 base3_2588_U))]) base3_2588_ok rfl ?_ base3_2588_leafM_ok ?_ base3_2588_rest
  · rw [base3_2588_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2588_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2588_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2588_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2588_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_2588_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 2589. A private group that is empty is not listed. -/
def base3_2589 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {0, 5}, {1, 3}, {1, 5}, {3, 5}, {2, 4, 5}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_2589_nz : NeZero base3_2589.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_2589_U : List (Fin base3_2589.n × Fin base3_2589.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (10 : Fin 14))]

theorem base3_2589_unknowns : base3_2589.unknownList = base3_2589_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_2589_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 5), (.pos (.cap 1), 2), (.pos (.cap 4), 1),
    (.pos (.floor {0, 2} [0, 1, 3]), 2), (.pos (.floor {0, 3} [0, 1, 4, 7]), 3), (.pos (.floor {0, 4} [0, 1, 5, 8]), 2),
    (.pos (.floor {1, 3} [0, 2, 4, 10]), 1), (.pos (.floor {2, 3} [0, 3, 4]), 1), (.pos (.floor {3, 4} [0, 4, 5]), 1),
    (.pos (.contact 0 2), 4), (.pos (.contact 0 3), 2), (.pos (.contact 0 5), 2),
    (.pos (.pair 1 2 (none : Option (Fin 14))), 2), (.pos (.nosilent 0 7 1 4), 2), (.pos (.nosilent 0 8 1 5), 3),
    (.pos (.nosilent 0 10 2 4), 4), (.pos (.sees 0 5 [6, 9, 11, 12, 13]), 5), (.pos (.sees 1 5 [6, 9, 11, 12, 13]), 2),
    (.pos (.sees 4 5 [6, 9, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_2589_leafM : List (List ℕ) :=
  [[], [], [], [11], [147], [291], [1045], [25], [49], [], [], [], [], [], [], [], [14912], [14912], [14912]]

/-- The masks are those of the entries. -/
theorem base3_2589_leafM_ok : base3_2589_leafM = base3_2589_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_2589_plainE : base3_2589.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_2589_inj : Function.Injective base3_2589.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_2589_ok : Leaf.okPart base3_2589 [] base3_2589_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_2589_chunk0 : Leaf.unkPartM base3_2589_leaf base3_2589_leafM (List.take 32 base3_2589_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_2589_chunk1 : Leaf.unkPartM base3_2589_leaf base3_2589_leafM (List.take 32 (List.drop 32 base3_2589_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_2589_chunk2 : Leaf.unkPartM base3_2589_leaf base3_2589_leafM (List.take 32 (List.drop 64 base3_2589_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_2589_chunk3 : Leaf.unkPartM base3_2589_leaf base3_2589_leafM (List.take 32 (List.drop 96 base3_2589_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_2589_rest : Leaf.restPart base3_2589 base3_2589_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_2589_checked : Leaf.check base3_2589 [] base3_2589_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_2589) (ok := base3_2589_leaf) (chunks := [(List.take 32 base3_2589_U), (List.take 32 (List.drop 32 base3_2589_U)), (List.take 32 (List.drop 64 base3_2589_U)), (List.take 32 (List.drop 96 base3_2589_U))]) base3_2589_ok rfl ?_ base3_2589_leafM_ok ?_ base3_2589_rest
  · rw [base3_2589_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2589_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2589_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2589_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_2589_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 2590. A private group that is empty is not listed. -/
def base3_2590 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {1, 3}, {2, 5}, {3, 5}, {1, 4, 5}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 1, 2, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_2590_nz : NeZero base3_2590.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_2590_U : List (Fin base3_2590.n × Fin base3_2590.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (7 : Fin 13))]

theorem base3_2590_unknowns : base3_2590.unknownList = base3_2590_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_2590_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.floor {0, 1} [0, 1, 2]), 1), (.pos (.floor {0, 4} [0, 1, 5, 8]), 1), (.pos (.floor {1, 2} [0, 2, 3]), 1),
    (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 9]), 1), (.pos (.contact 0 3), 1), (.pos (.contact 0 4), 1),
    (.pos (.contact 0 5), 1), (.pos (.pair 1 3 (none : Option (Fin 13))), 1), (.pos (.nosilent 0 7 1 4), 1),
    (.pos (.nosilent 0 8 1 5), 1), (.pos (.nosilent 0 9 2 4), 1), (.pos (.sees 0 5 [6, 10, 11, 12]), 2),
    (.pos (.sees 1 5 [6, 10, 11, 12]), 1), (.pos (.sees 2 4 [5, 8, 12]), 1), (.pos (.sees 2 5 [6, 10, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_2590_leafM : List (List ℕ) :=
  [[], [], [], [7], [291], [13], [663], [], [], [], [], [], [], [], [7232], [7232], [4384], [7232]]

/-- The masks are those of the entries. -/
theorem base3_2590_leafM_ok : base3_2590_leafM = base3_2590_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_2590_plainE : base3_2590.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_2590_inj : Function.Injective base3_2590.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_2590_ok : Leaf.okPart base3_2590 [] base3_2590_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_2590_chunk0 : Leaf.unkPartM base3_2590_leaf base3_2590_leafM (List.take 32 base3_2590_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_2590_chunk1 : Leaf.unkPartM base3_2590_leaf base3_2590_leafM (List.take 32 (List.drop 32 base3_2590_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_2590_chunk2 : Leaf.unkPartM base3_2590_leaf base3_2590_leafM (List.take 32 (List.drop 64 base3_2590_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_2590_chunk3 : Leaf.unkPartM base3_2590_leaf base3_2590_leafM (List.take 32 (List.drop 96 base3_2590_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_2590_rest : Leaf.restPart base3_2590 base3_2590_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_2590_checked : Leaf.check base3_2590 [] base3_2590_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_2590) (ok := base3_2590_leaf) (chunks := [(List.take 32 base3_2590_U), (List.take 32 (List.drop 32 base3_2590_U)), (List.take 32 (List.drop 64 base3_2590_U)), (List.take 32 (List.drop 96 base3_2590_U))]) base3_2590_ok rfl ?_ base3_2590_leafM_ok ?_ base3_2590_rest
  · rw [base3_2590_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2590_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2590_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2590_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_2590_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 2591. A private group that is empty is not listed. -/
def base3_2591 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {1, 3}, {1, 5}, {3, 5}, {2, 4, 5}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 1, 2, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_2591_nz : NeZero base3_2591.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_2591_U : List (Fin base3_2591.n × Fin base3_2591.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (9 : Fin 13))]

theorem base3_2591_unknowns : base3_2591.unknownList = base3_2591_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_2591_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.paircap 8 9), 1),
    (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {0, 2} [0, 1, 3]), 1), (.pos (.floor {0, 3} [0, 1, 4, 7]), 1),
    (.pos (.floor {0, 4} [0, 1, 5, 8]), 1), (.pos (.contact 0 2), 2), (.pos (.contact 0 3), 1),
    (.pos (.contact 0 5), 1), (.pos (.pair 1 2 (none : Option (Fin 13))), 1), (.pos (.nosilent 0 7 1 4), 1),
    (.pos (.nosilent 0 8 1 5), 1), (.pos (.nosilent 0 9 2 4), 2), (.pos (.sees 0 5 [6, 10, 11, 12]), 2),
    (.pos (.sees 1 5 [6, 10, 11, 12]), 1), (.pos (.sees 9 0 [1, 7, 8]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_2591_leafM : List (List ℕ) :=
  [[], [], [], [17], [11], [147], [291], [], [], [], [], [], [], [], [7232], [7232], [386]]

/-- The masks are those of the entries. -/
theorem base3_2591_leafM_ok : base3_2591_leafM = base3_2591_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_2591_plainE : base3_2591.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_2591_inj : Function.Injective base3_2591.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_2591_ok : Leaf.okPart base3_2591 [] base3_2591_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_2591_chunk0 : Leaf.unkPartM base3_2591_leaf base3_2591_leafM (List.take 32 base3_2591_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_2591_chunk1 : Leaf.unkPartM base3_2591_leaf base3_2591_leafM (List.take 32 (List.drop 32 base3_2591_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_2591_chunk2 : Leaf.unkPartM base3_2591_leaf base3_2591_leafM (List.take 32 (List.drop 64 base3_2591_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_2591_chunk3 : Leaf.unkPartM base3_2591_leaf base3_2591_leafM (List.take 32 (List.drop 96 base3_2591_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_2591_rest : Leaf.restPart base3_2591 base3_2591_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_2591_checked : Leaf.check base3_2591 [] base3_2591_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_2591) (ok := base3_2591_leaf) (chunks := [(List.take 32 base3_2591_U), (List.take 32 (List.drop 32 base3_2591_U)), (List.take 32 (List.drop 64 base3_2591_U)), (List.take 32 (List.drop 96 base3_2591_U))]) base3_2591_ok rfl ?_ base3_2591_leafM_ok ?_ base3_2591_rest
  · rw [base3_2591_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2591_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2591_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2591_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_2591_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 2592. A private group that is empty is not listed. -/
def base3_2592 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {1, 3}, {1, 5}, {4, 5}, {2, 3, 5}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 2, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_2592_nz : NeZero base3_2592.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_2592_U : List (Fin base3_2592.n × Fin base3_2592.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (8 : Fin 13))]

theorem base3_2592_unknowns : base3_2592.unknownList = base3_2592_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_2592_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 4), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.floor {0, 3} [0, 1, 4, 7]), 1), (.pos (.floor {1, 3} [0, 2, 4, 9]), 1), (.pos (.floor {3, 4} [0, 4, 5]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 2),
    (.pos (.nosilent 0 7 1 4), 1), (.pos (.nosilent 0 8 1 5), 2), (.pos (.nosilent 0 9 2 4), 1),
    (.pos (.sees 0 5 [6, 10, 11, 12]), 2), (.pos (.sees 4 2 [3, 12]), 1), (.pos (.sees 4 5 [6, 10, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_2592_leafM : List (List ℕ) :=
  [[], [], [33], [147], [533], [49], [], [], [], [], [], [], [7232], [4104], [7232]]

/-- The masks are those of the entries. -/
theorem base3_2592_leafM_ok : base3_2592_leafM = base3_2592_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_2592_plainE : base3_2592.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_2592_inj : Function.Injective base3_2592.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_2592_ok : Leaf.okPart base3_2592 [] base3_2592_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_2592_chunk0 : Leaf.unkPartM base3_2592_leaf base3_2592_leafM (List.take 32 base3_2592_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_2592_chunk1 : Leaf.unkPartM base3_2592_leaf base3_2592_leafM (List.take 32 (List.drop 32 base3_2592_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_2592_chunk2 : Leaf.unkPartM base3_2592_leaf base3_2592_leafM (List.take 32 (List.drop 64 base3_2592_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_2592_chunk3 : Leaf.unkPartM base3_2592_leaf base3_2592_leafM (List.take 32 (List.drop 96 base3_2592_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_2592_rest : Leaf.restPart base3_2592 base3_2592_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_2592_checked : Leaf.check base3_2592 [] base3_2592_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_2592) (ok := base3_2592_leaf) (chunks := [(List.take 32 base3_2592_U), (List.take 32 (List.drop 32 base3_2592_U)), (List.take 32 (List.drop 64 base3_2592_U)), (List.take 32 (List.drop 96 base3_2592_U))]) base3_2592_ok rfl ?_ base3_2592_leafM_ok ?_ base3_2592_rest
  · rw [base3_2592_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2592_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2592_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2592_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_2592_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 2593. A private group that is empty is not listed. -/
def base3_2593 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {1, 3}, {1, 5}, {2, 5}, {3, 5}, {2, 4, 5}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_2593_nz : NeZero base3_2593.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_2593_U : List (Fin base3_2593.n × Fin base3_2593.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base3_2593_unknowns : base3_2593.unknownList = base3_2593_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_2593_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 1), 1), (.pos (.cap 4), 1),
    (.pos (.floor {0, 1} [0, 1, 2]), 1), (.pos (.floor {0, 2} [0, 1, 3]), 1), (.pos (.floor {0, 3} [0, 1, 4, 7]), 2),
    (.pos (.floor {0, 4} [0, 1, 5, 8]), 1), (.pos (.floor {1, 3} [0, 2, 4, 9]), 1), (.pos (.floor {2, 3} [0, 3, 4]), 1),
    (.pos (.floor {3, 4} [0, 4, 5]), 1), (.pos (.contact 0 2), 2), (.pos (.contact 0 3), 2),
    (.pos (.contact 0 5), 2), (.pos (.nosilent 0 7 1 4), 2), (.pos (.nosilent 0 8 1 5), 3),
    (.pos (.nosilent 0 9 2 4), 3), (.pos (.sees 0 5 [6, 10, 11, 12, 13]), 4), (.pos (.sees 1 5 [6, 10, 11, 12, 13]), 1),
    (.pos (.sees 4 5 [6, 10, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_2593_leafM : List (List ℕ) :=
  [[], [], [], [7], [11], [147], [291], [533], [25], [49], [], [], [], [], [], [], [15424], [15424], [15424]]

/-- The masks are those of the entries. -/
theorem base3_2593_leafM_ok : base3_2593_leafM = base3_2593_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_2593_plainE : base3_2593.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_2593_inj : Function.Injective base3_2593.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_2593_ok : Leaf.okPart base3_2593 [] base3_2593_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_2593_chunk0 : Leaf.unkPartM base3_2593_leaf base3_2593_leafM (List.take 32 base3_2593_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_2593_chunk1 : Leaf.unkPartM base3_2593_leaf base3_2593_leafM (List.take 32 (List.drop 32 base3_2593_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_2593_chunk2 : Leaf.unkPartM base3_2593_leaf base3_2593_leafM (List.take 32 (List.drop 64 base3_2593_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_2593_chunk3 : Leaf.unkPartM base3_2593_leaf base3_2593_leafM (List.take 32 (List.drop 96 base3_2593_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_2593_chunk4 : Leaf.unkPartM base3_2593_leaf base3_2593_leafM (List.take 32 (List.drop 128 base3_2593_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_2593_rest : Leaf.restPart base3_2593 base3_2593_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_2593_checked : Leaf.check base3_2593 [] base3_2593_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_2593) (ok := base3_2593_leaf) (chunks := [(List.take 32 base3_2593_U), (List.take 32 (List.drop 32 base3_2593_U)), (List.take 32 (List.drop 64 base3_2593_U)), (List.take 32 (List.drop 96 base3_2593_U)), (List.take 32 (List.drop 128 base3_2593_U))]) base3_2593_ok rfl ?_ base3_2593_leafM_ok ?_ base3_2593_rest
  · rw [base3_2593_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2593_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2593_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2593_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2593_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_2593_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 2594. A private group that is empty is not listed. -/
def base3_2594 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {1, 3}, {1, 5}, {3, 5}, {2, 4, 5}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 2, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_2594_nz : NeZero base3_2594.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_2594_U : List (Fin base3_2594.n × Fin base3_2594.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (9 : Fin 13))]

theorem base3_2594_unknowns : base3_2594.unknownList = base3_2594_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_2594_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 1), 1), (.pos (.cap 4), 1),
    (.pos (.floor {0, 1} [0, 1, 2]), 1), (.pos (.floor {0, 2} [0, 1, 3]), 1), (.pos (.floor {0, 3} [0, 1, 4, 7]), 2),
    (.pos (.floor {0, 4} [0, 1, 5, 8]), 1), (.pos (.floor {1, 3} [0, 2, 4, 9]), 1), (.pos (.floor {2, 3} [0, 3, 4]), 1),
    (.pos (.floor {3, 4} [0, 4, 5]), 1), (.pos (.contact 0 2), 2), (.pos (.contact 0 3), 2),
    (.pos (.contact 0 5), 2), (.pos (.nosilent 0 7 1 4), 2), (.pos (.nosilent 0 8 1 5), 3),
    (.pos (.nosilent 0 9 2 4), 3), (.pos (.sees 0 5 [6, 10, 11, 12]), 4), (.pos (.sees 1 5 [6, 10, 11, 12]), 1),
    (.pos (.sees 4 5 [6, 10, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_2594_leafM : List (List ℕ) :=
  [[], [], [], [7], [11], [147], [291], [533], [25], [49], [], [], [], [], [], [], [7232], [7232], [7232]]

/-- The masks are those of the entries. -/
theorem base3_2594_leafM_ok : base3_2594_leafM = base3_2594_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_2594_plainE : base3_2594.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_2594_inj : Function.Injective base3_2594.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_2594_ok : Leaf.okPart base3_2594 [] base3_2594_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_2594_chunk0 : Leaf.unkPartM base3_2594_leaf base3_2594_leafM (List.take 32 base3_2594_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_2594_chunk1 : Leaf.unkPartM base3_2594_leaf base3_2594_leafM (List.take 32 (List.drop 32 base3_2594_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_2594_chunk2 : Leaf.unkPartM base3_2594_leaf base3_2594_leafM (List.take 32 (List.drop 64 base3_2594_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_2594_chunk3 : Leaf.unkPartM base3_2594_leaf base3_2594_leafM (List.take 32 (List.drop 96 base3_2594_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_2594_rest : Leaf.restPart base3_2594 base3_2594_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_2594_checked : Leaf.check base3_2594 [] base3_2594_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_2594) (ok := base3_2594_leaf) (chunks := [(List.take 32 base3_2594_U), (List.take 32 (List.drop 32 base3_2594_U)), (List.take 32 (List.drop 64 base3_2594_U)), (List.take 32 (List.drop 96 base3_2594_U))]) base3_2594_ok rfl ?_ base3_2594_leafM_ok ?_ base3_2594_rest
  · rw [base3_2594_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2594_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2594_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2594_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_2594_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 2595. A private group that is empty is not listed. -/
def base3_2595 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {1, 3}, {1, 5}, {3, 5}, {4, 5}, {2, 4, 5}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_2595_nz : NeZero base3_2595.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_2595_U : List (Fin base3_2595.n × Fin base3_2595.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base3_2595_unknowns : base3_2595.unknownList = base3_2595_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_2595_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 5), (.pos (.cap 1), 2), (.pos (.cap 4), 1),
    (.pos (.floor {0, 1} [0, 1, 2]), 2), (.pos (.floor {0, 3} [0, 1, 4, 7]), 3), (.pos (.floor {0, 4} [0, 1, 5, 8]), 2),
    (.pos (.floor {1, 3} [0, 2, 4, 9]), 1), (.pos (.floor {2, 3} [0, 3, 4]), 1), (.pos (.floor {3, 4} [0, 4, 5]), 1),
    (.pos (.contact 0 2), 2), (.pos (.contact 0 3), 4), (.pos (.contact 0 5), 2),
    (.pos (.pair 1 3 (none : Option (Fin 14))), 2), (.pos (.nosilent 0 7 1 4), 2), (.pos (.nosilent 0 8 1 5), 3),
    (.pos (.nosilent 0 9 2 4), 4), (.pos (.sees 0 5 [6, 10, 11, 12, 13]), 5), (.pos (.sees 1 5 [6, 10, 11, 12, 13]), 2),
    (.pos (.sees 4 5 [6, 10, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_2595_leafM : List (List ℕ) :=
  [[], [], [], [7], [147], [291], [533], [25], [49], [], [], [], [], [], [], [], [15424], [15424], [15424]]

/-- The masks are those of the entries. -/
theorem base3_2595_leafM_ok : base3_2595_leafM = base3_2595_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_2595_plainE : base3_2595.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_2595_inj : Function.Injective base3_2595.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_2595_ok : Leaf.okPart base3_2595 [] base3_2595_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_2595_chunk0 : Leaf.unkPartM base3_2595_leaf base3_2595_leafM (List.take 32 base3_2595_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_2595_chunk1 : Leaf.unkPartM base3_2595_leaf base3_2595_leafM (List.take 32 (List.drop 32 base3_2595_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_2595_chunk2 : Leaf.unkPartM base3_2595_leaf base3_2595_leafM (List.take 32 (List.drop 64 base3_2595_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_2595_chunk3 : Leaf.unkPartM base3_2595_leaf base3_2595_leafM (List.take 32 (List.drop 96 base3_2595_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_2595_rest : Leaf.restPart base3_2595 base3_2595_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_2595_checked : Leaf.check base3_2595 [] base3_2595_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_2595) (ok := base3_2595_leaf) (chunks := [(List.take 32 base3_2595_U), (List.take 32 (List.drop 32 base3_2595_U)), (List.take 32 (List.drop 64 base3_2595_U)), (List.take 32 (List.drop 96 base3_2595_U))]) base3_2595_ok rfl ?_ base3_2595_leafM_ok ?_ base3_2595_rest
  · rw [base3_2595_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2595_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2595_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2595_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_2595_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 2596. A private group that is empty is not listed. -/
def base3_2596 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {2, 5}, {3, 4}, {4, 5}, {1, 3, 5}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 2, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_2596_nz : NeZero base3_2596.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_2596_U : List (Fin base3_2596.n × Fin base3_2596.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (8 : Fin 13))]

theorem base3_2596_unknowns : base3_2596.unknownList = base3_2596_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_2596_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 4), 1),
    (.pos (.cap 5), 1), (.pos (.floor {0, 3} [0, 1, 4, 7]), 1), (.pos (.floor {0, 4} [0, 1, 5, 8]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 10]), 1), (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 7, 8, 10]), 1), (.pos (.contact 0 2), 2),
    (.pos (.contact 0 3), 2), (.pos (.pair 1 2 (none : Option (Fin 13))), 1), (.pos (.pair 1 3 (none : Option (Fin 13))), 1),
    (.pos (.pair 2 5 (none : Option (Fin 13))), 1), (.pos (.pair 3 4 (none : Option (Fin 13))), 1), (.pos (.pair 3 5 (none : Option (Fin 13))), 1),
    (.pos (.sees 0 5 [6, 9, 11, 12]), 2), (.pos (.sees 1 5 [6, 9, 11, 12]), 1), (.pos (.sees 4 1 [2, 12]), 1),
    (.pos (.sees 4 5 [6, 9, 11, 12]), 1), (.pos (.sees 5 5 [6, 9, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_2596_leafM : List (List ℕ) :=
  [[], [], [], [], [147], [291], [1073], [1459], [], [], [], [], [], [], [], [6720], [6720], [4100], [6720], [6720]]

/-- The masks are those of the entries. -/
theorem base3_2596_leafM_ok : base3_2596_leafM = base3_2596_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_2596_plainE : base3_2596.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_2596_inj : Function.Injective base3_2596.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_2596_ok : Leaf.okPart base3_2596 [] base3_2596_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_2596_chunk0 : Leaf.unkPartM base3_2596_leaf base3_2596_leafM (List.take 32 base3_2596_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_2596_chunk1 : Leaf.unkPartM base3_2596_leaf base3_2596_leafM (List.take 32 (List.drop 32 base3_2596_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_2596_chunk2 : Leaf.unkPartM base3_2596_leaf base3_2596_leafM (List.take 32 (List.drop 64 base3_2596_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_2596_chunk3 : Leaf.unkPartM base3_2596_leaf base3_2596_leafM (List.take 32 (List.drop 96 base3_2596_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_2596_rest : Leaf.restPart base3_2596 base3_2596_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_2596_checked : Leaf.check base3_2596 [] base3_2596_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_2596) (ok := base3_2596_leaf) (chunks := [(List.take 32 base3_2596_U), (List.take 32 (List.drop 32 base3_2596_U)), (List.take 32 (List.drop 64 base3_2596_U)), (List.take 32 (List.drop 96 base3_2596_U))]) base3_2596_ok rfl ?_ base3_2596_leafM_ok ?_ base3_2596_rest
  · rw [base3_2596_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2596_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2596_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2596_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_2596_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 2597. A private group that is empty is not listed. -/
def base3_2597 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {2, 5}, {4, 5}, {1, 3, 5}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 2, 2, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_2597_nz : NeZero base3_2597.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_2597_U : List (Fin base3_2597.n × Fin base3_2597.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((1 : Fin 12), (11 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (7 : Fin 12)), ((2 : Fin 12), (8 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (8 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (11 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (8 : Fin 12)), ((4 : Fin 12), (9 : Fin 12)), ((4 : Fin 12), (10 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (9 : Fin 12)), ((5 : Fin 12), (11 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (2 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (10 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (2 : Fin 12)), ((8 : Fin 12), (3 : Fin 12)), ((8 : Fin 12), (4 : Fin 12)), ((8 : Fin 12), (6 : Fin 12)), ((8 : Fin 12), (9 : Fin 12)), ((8 : Fin 12), (11 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (4 : Fin 12)), ((9 : Fin 12), (5 : Fin 12)), ((9 : Fin 12), (7 : Fin 12)), ((9 : Fin 12), (8 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (4 : Fin 12)), ((10 : Fin 12), (7 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (1 : Fin 12)), ((11 : Fin 12), (3 : Fin 12)), ((11 : Fin 12), (5 : Fin 12)), ((11 : Fin 12), (8 : Fin 12))]

theorem base3_2597_unknowns : base3_2597.unknownList = base3_2597_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_2597_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 1), 1), (.pos (.floor {0, 3} [0, 1, 4, 7]), 1),
    (.pos (.floor {0, 4} [0, 1, 5, 8]), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.pair 1 2 (none : Option (Fin 12))), 1), (.pos (.pair 1 3 (none : Option (Fin 12))), 1), (.pos (.sees 0 5 [6, 9, 10, 11]), 1),
    (.pos (.sees 1 5 [6, 9, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_2597_leafM : List (List ℕ) :=
  [[], [], [147], [291], [], [], [], [], [3648], [3648]]

/-- The masks are those of the entries. -/
theorem base3_2597_leafM_ok : base3_2597_leafM = base3_2597_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_2597_plainE : base3_2597.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_2597_inj : Function.Injective base3_2597.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_2597_ok : Leaf.okPart base3_2597 [] base3_2597_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_2597_chunk0 : Leaf.unkPartM base3_2597_leaf base3_2597_leafM (List.take 32 base3_2597_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_2597_chunk1 : Leaf.unkPartM base3_2597_leaf base3_2597_leafM (List.take 32 (List.drop 32 base3_2597_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_2597_chunk2 : Leaf.unkPartM base3_2597_leaf base3_2597_leafM (List.take 32 (List.drop 64 base3_2597_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_2597_chunk3 : Leaf.unkPartM base3_2597_leaf base3_2597_leafM (List.take 32 (List.drop 96 base3_2597_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_2597_rest : Leaf.restPart base3_2597 base3_2597_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_2597_checked : Leaf.check base3_2597 [] base3_2597_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_2597) (ok := base3_2597_leaf) (chunks := [(List.take 32 base3_2597_U), (List.take 32 (List.drop 32 base3_2597_U)), (List.take 32 (List.drop 64 base3_2597_U)), (List.take 32 (List.drop 96 base3_2597_U))]) base3_2597_ok rfl ?_ base3_2597_leafM_ok ?_ base3_2597_rest
  · rw [base3_2597_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2597_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2597_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2597_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_2597_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 2598. A private group that is empty is not listed. -/
def base3_2598 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 3}, {1, 5}, {2, 3}, {2, 5}, {4, 5}, {0, 4, 5}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_2598_nz : NeZero base3_2598.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_2598_U : List (Fin base3_2598.n × Fin base3_2598.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (10 : Fin 14))]

theorem base3_2598_unknowns : base3_2598.unknownList = base3_2598_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_2598_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 4), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.floor {0, 3} [0, 1, 4, 7]), 1), (.pos (.floor {1, 3} [0, 2, 4, 8]), 1), (.pos (.floor {2, 3} [0, 3, 4, 10]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 4), 1), (.pos (.nosilent 0 8 2 4), 1),
    (.pos (.nosilent 0 10 3 4), 1), (.pos (.pair 4 5 (none : Option (Fin 14))), 1), (.pos (.sees 0 5 [6, 9, 11, 12, 13]), 2),
    (.pos (.sees 4 5 [6, 9, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_2598_leafM : List (List ℕ) :=
  [[], [], [33], [147], [277], [1049], [], [], [], [], [], [], [], [], [14912], [14912]]

/-- The masks are those of the entries. -/
theorem base3_2598_leafM_ok : base3_2598_leafM = base3_2598_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_2598_plainE : base3_2598.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_2598_inj : Function.Injective base3_2598.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_2598_ok : Leaf.okPart base3_2598 [] base3_2598_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_2598_chunk0 : Leaf.unkPartM base3_2598_leaf base3_2598_leafM (List.take 32 base3_2598_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_2598_chunk1 : Leaf.unkPartM base3_2598_leaf base3_2598_leafM (List.take 32 (List.drop 32 base3_2598_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_2598_chunk2 : Leaf.unkPartM base3_2598_leaf base3_2598_leafM (List.take 32 (List.drop 64 base3_2598_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_2598_chunk3 : Leaf.unkPartM base3_2598_leaf base3_2598_leafM (List.take 32 (List.drop 96 base3_2598_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_2598_chunk4 : Leaf.unkPartM base3_2598_leaf base3_2598_leafM (List.take 32 (List.drop 128 base3_2598_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_2598_rest : Leaf.restPart base3_2598 base3_2598_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_2598_checked : Leaf.check base3_2598 [] base3_2598_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_2598) (ok := base3_2598_leaf) (chunks := [(List.take 32 base3_2598_U), (List.take 32 (List.drop 32 base3_2598_U)), (List.take 32 (List.drop 64 base3_2598_U)), (List.take 32 (List.drop 96 base3_2598_U)), (List.take 32 (List.drop 128 base3_2598_U))]) base3_2598_ok rfl ?_ base3_2598_leafM_ok ?_ base3_2598_rest
  · rw [base3_2598_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2598_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2598_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2598_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2598_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_2598_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 2599. A private group that is empty is not listed. -/
def base3_2599 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 3}, {1, 5}, {2, 4}, {2, 5}, {3, 5}, {0, 4, 5}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_2599_nz : NeZero base3_2599.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_2599_U : List (Fin base3_2599.n × Fin base3_2599.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base3_2599_unknowns : base3_2599.unknownList = base3_2599_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_2599_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 4), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.floor {0, 3} [0, 1, 4, 7]), 1), (.pos (.floor {1, 3} [0, 2, 4, 8]), 1), (.pos (.floor {3, 4} [0, 4, 5]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 2),
    (.pos (.nosilent 0 7 1 4), 1), (.pos (.nosilent 0 8 2 4), 1), (.pos (.pair 3 4 (none : Option (Fin 14))), 1),
    (.pos (.nosilent 0 10 3 5), 2), (.pos (.sees 0 5 [6, 9, 11, 12, 13]), 2), (.pos (.sees 4 5 [6, 9, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_2599_leafM : List (List ℕ) :=
  [[], [], [33], [147], [277], [49], [], [], [], [], [], [], [], [14912], [14912]]

/-- The masks are those of the entries. -/
theorem base3_2599_leafM_ok : base3_2599_leafM = base3_2599_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_2599_plainE : base3_2599.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_2599_inj : Function.Injective base3_2599.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_2599_ok : Leaf.okPart base3_2599 [] base3_2599_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_2599_chunk0 : Leaf.unkPartM base3_2599_leaf base3_2599_leafM (List.take 32 base3_2599_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_2599_chunk1 : Leaf.unkPartM base3_2599_leaf base3_2599_leafM (List.take 32 (List.drop 32 base3_2599_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_2599_chunk2 : Leaf.unkPartM base3_2599_leaf base3_2599_leafM (List.take 32 (List.drop 64 base3_2599_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_2599_chunk3 : Leaf.unkPartM base3_2599_leaf base3_2599_leafM (List.take 32 (List.drop 96 base3_2599_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_2599_rest : Leaf.restPart base3_2599 base3_2599_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_2599_checked : Leaf.check base3_2599 [] base3_2599_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_2599) (ok := base3_2599_leaf) (chunks := [(List.take 32 base3_2599_U), (List.take 32 (List.drop 32 base3_2599_U)), (List.take 32 (List.drop 64 base3_2599_U)), (List.take 32 (List.drop 96 base3_2599_U))]) base3_2599_ok rfl ?_ base3_2599_leafM_ok ?_ base3_2599_rest
  · rw [base3_2599_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2599_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2599_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_2599_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_2599_chunk3

end Erdos151
