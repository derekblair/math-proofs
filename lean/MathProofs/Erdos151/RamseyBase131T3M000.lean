import MathProofs.Erdos151.RamseyClassFast

/-! Representatives 0 to 13 of the count triple (7, 19, 37) at 131 edges.
Every representative is a configuration with one leaf whose certificate the kernel
checks in parts: the entries, the unknowns in chunks (by the values of their positions and
the bit masks of their lists), and the remaining conditions. The unknowns are listed once;
the chunks are cuts of that list. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
representative 0. A private group that is empty is not listed. -/
def base3_0000 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 2}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 3, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0000_nz : NeZero base3_0000.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0000_U : List (Fin base3_0000.n × Fin base3_0000.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (7 : Fin 12)), ((2 : Fin 12), (8 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (8 : Fin 12)), ((3 : Fin 12), (9 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (10 : Fin 12)), ((4 : Fin 12), (11 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (9 : Fin 12)), ((5 : Fin 12), (11 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (8 : Fin 12)), ((6 : Fin 12), (11 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (2 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (10 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (2 : Fin 12)), ((8 : Fin 12), (3 : Fin 12)), ((8 : Fin 12), (6 : Fin 12)), ((8 : Fin 12), (11 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (3 : Fin 12)), ((9 : Fin 12), (5 : Fin 12)), ((9 : Fin 12), (11 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (4 : Fin 12)), ((10 : Fin 12), (7 : Fin 12)), ((10 : Fin 12), (11 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (4 : Fin 12)), ((11 : Fin 12), (5 : Fin 12)), ((11 : Fin 12), (6 : Fin 12)), ((11 : Fin 12), (8 : Fin 12)), ((11 : Fin 12), (9 : Fin 12)), ((11 : Fin 12), (10 : Fin 12))]

theorem base3_0000_unknowns : base3_0000.unknownList = base3_0000_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0000_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 4), 1), (.pos (.paircap 5 6), 1),
    (.pos (.paircap 5 9), 1), (.pos (.paircap 6 8), 1), (.pos (.floor {0, 3} [0, 1, 4, 7]), 1),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 11]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 8, 9, 10]), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1), (.pos (.pair 3 4 (none : Option (Fin 12))), 1), (.pos (.sees 4 1 [2, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0000_leafM : List (List ℕ) :=
  [[], [], [], [], [], [147], [], [1905], [], [], [], [2052]]

/-- The masks are those of the entries. -/
theorem base3_0000_leafM_ok : base3_0000_leafM = base3_0000_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0000_plainE : base3_0000.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0000_inj : Function.Injective base3_0000.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0000_ok : Leaf.okPart base3_0000 [] base3_0000_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0000_chunk0 : Leaf.unkPartM base3_0000_leaf base3_0000_leafM (List.take 32 base3_0000_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0000_chunk1 : Leaf.unkPartM base3_0000_leaf base3_0000_leafM (List.take 32 (List.drop 32 base3_0000_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0000_chunk2 : Leaf.unkPartM base3_0000_leaf base3_0000_leafM (List.take 32 (List.drop 64 base3_0000_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_0000_chunk3 : Leaf.unkPartM base3_0000_leaf base3_0000_leafM (List.take 32 (List.drop 96 base3_0000_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0000_rest : Leaf.restPart base3_0000 base3_0000_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0000_checked : Leaf.check base3_0000 [] base3_0000_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0000) (ok := base3_0000_leaf) (chunks := [(List.take 32 base3_0000_U), (List.take 32 (List.drop 32 base3_0000_U)), (List.take 32 (List.drop 64 base3_0000_U)), (List.take 32 (List.drop 96 base3_0000_U))]) base3_0000_ok rfl ?_ base3_0000_leafM_ok ?_ base3_0000_rest
  · rw [base3_0000_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0000_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0000_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0000_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0000_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 1. A private group that is empty is not listed. -/
def base3_0001 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 2}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 2, 2, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0001_nz : NeZero base3_0001.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0001_U : List (Fin base3_0001.n × Fin base3_0001.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (7 : Fin 12)), ((2 : Fin 12), (8 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (8 : Fin 12)), ((3 : Fin 12), (9 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (10 : Fin 12)), ((4 : Fin 12), (11 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (9 : Fin 12)), ((5 : Fin 12), (11 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (8 : Fin 12)), ((6 : Fin 12), (11 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (2 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (9 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (2 : Fin 12)), ((8 : Fin 12), (3 : Fin 12)), ((8 : Fin 12), (6 : Fin 12)), ((8 : Fin 12), (11 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (3 : Fin 12)), ((9 : Fin 12), (5 : Fin 12)), ((9 : Fin 12), (7 : Fin 12)), ((9 : Fin 12), (11 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (4 : Fin 12)), ((10 : Fin 12), (11 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (4 : Fin 12)), ((11 : Fin 12), (5 : Fin 12)), ((11 : Fin 12), (6 : Fin 12)), ((11 : Fin 12), (8 : Fin 12)), ((11 : Fin 12), (9 : Fin 12)), ((11 : Fin 12), (10 : Fin 12))]

theorem base3_0001_unknowns : base3_0001.unknownList = base3_0001_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0001_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 8), (.pos (.cap 4), 3), (.pos (.cap 5), 4),
    (.pos (.cap 6), 3), (.pos (.cap 8), 1), (.pos (.cap 10), 1),
    (.pos (.floor {0, 4} [0, 1, 5, 7]), 2), (.pos (.floor {2, 3} [0, 3, 4]), 2), (.pos (.floor {3, 5} [0, 4, 6, 9]), 2),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 11]), 8), (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 7, 8]), 1), (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 7, 10]), 1),
    (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 8]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 10]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 8]), 1),
    (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 10]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 8, 9, 10]), 4), (.pos (.contact 0 1), 4),
    (.pos (.contact 0 2), 6), (.pos (.contact 0 3), 4), (.pos (.pair 2 4 (none : Option (Fin 12))), 1),
    (.pos (.pair 2 5 (none : Option (Fin 12))), 1), (.pos (.pair 2 6 (none : Option (Fin 12))), 2), (.pos (.pair 3 6 (none : Option (Fin 12))), 1),
    (.pos (.sees 0 5 [6, 9, 10]), 2), (.pos (.sees 4 0 [1, 7, 11]), 2), (.pos (.sees 4 1 [2, 11]), 1),
    (.pos (.sees 5 1 [2, 11]), 1), (.pos (.sees 5 2 [3, 11]), 2), (.pos (.sees 6 0 [1, 7, 11]), 2),
    (.pos (.sees 6 2 [3, 11]), 1), (.pos (.sees 11 4 [5, 7, 8, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0001_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [163], [25], [593], [], [435], [1251], [309], [1125], [313], [1129], [1905], [], [], [], [], [], [], [], [1600], [2178], [2052], [2052], [2056], [2178], [2056], [1440]]

/-- The masks are those of the entries. -/
theorem base3_0001_leafM_ok : base3_0001_leafM = base3_0001_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0001_plainE : base3_0001.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0001_inj : Function.Injective base3_0001.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0001_ok : Leaf.okPart base3_0001 [] base3_0001_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0001_chunk0 : Leaf.unkPartM base3_0001_leaf base3_0001_leafM (List.take 32 base3_0001_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0001_chunk1 : Leaf.unkPartM base3_0001_leaf base3_0001_leafM (List.take 32 (List.drop 32 base3_0001_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0001_chunk2 : Leaf.unkPartM base3_0001_leaf base3_0001_leafM (List.take 32 (List.drop 64 base3_0001_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_0001_chunk3 : Leaf.unkPartM base3_0001_leaf base3_0001_leafM (List.take 32 (List.drop 96 base3_0001_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0001_rest : Leaf.restPart base3_0001 base3_0001_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0001_checked : Leaf.check base3_0001 [] base3_0001_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0001) (ok := base3_0001_leaf) (chunks := [(List.take 32 base3_0001_U), (List.take 32 (List.drop 32 base3_0001_U)), (List.take 32 (List.drop 64 base3_0001_U)), (List.take 32 (List.drop 96 base3_0001_U))]) base3_0001_ok rfl ?_ base3_0001_leafM_ok ?_ base3_0001_rest
  · rw [base3_0001_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0001_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0001_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0001_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0001_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 2. A private group that is empty is not listed. -/
def base3_0002 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 2}],
   [7, 4, 4, 4, 3, 2, 2, 2, 2, 2, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0002_nz : NeZero base3_0002.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0002_U : List (Fin base3_0002.n × Fin base3_0002.n) :=
  [((0 : Fin 11), (0 : Fin 11)), ((0 : Fin 11), (1 : Fin 11)), ((0 : Fin 11), (2 : Fin 11)), ((0 : Fin 11), (3 : Fin 11)), ((0 : Fin 11), (4 : Fin 11)), ((0 : Fin 11), (5 : Fin 11)), ((0 : Fin 11), (6 : Fin 11)), ((0 : Fin 11), (7 : Fin 11)), ((0 : Fin 11), (8 : Fin 11)), ((0 : Fin 11), (9 : Fin 11)), ((0 : Fin 11), (10 : Fin 11)), ((1 : Fin 11), (0 : Fin 11)), ((1 : Fin 11), (2 : Fin 11)), ((1 : Fin 11), (3 : Fin 11)), ((1 : Fin 11), (4 : Fin 11)), ((1 : Fin 11), (5 : Fin 11)), ((1 : Fin 11), (6 : Fin 11)), ((1 : Fin 11), (7 : Fin 11)), ((1 : Fin 11), (8 : Fin 11)), ((1 : Fin 11), (9 : Fin 11)), ((2 : Fin 11), (0 : Fin 11)), ((2 : Fin 11), (1 : Fin 11)), ((2 : Fin 11), (3 : Fin 11)), ((2 : Fin 11), (4 : Fin 11)), ((2 : Fin 11), (5 : Fin 11)), ((2 : Fin 11), (6 : Fin 11)), ((2 : Fin 11), (7 : Fin 11)), ((2 : Fin 11), (8 : Fin 11)), ((2 : Fin 11), (9 : Fin 11)), ((3 : Fin 11), (0 : Fin 11)), ((3 : Fin 11), (1 : Fin 11)), ((3 : Fin 11), (2 : Fin 11)), ((3 : Fin 11), (4 : Fin 11)), ((3 : Fin 11), (5 : Fin 11)), ((3 : Fin 11), (6 : Fin 11)), ((3 : Fin 11), (7 : Fin 11)), ((3 : Fin 11), (8 : Fin 11)), ((3 : Fin 11), (9 : Fin 11)), ((4 : Fin 11), (0 : Fin 11)), ((4 : Fin 11), (1 : Fin 11)), ((4 : Fin 11), (2 : Fin 11)), ((4 : Fin 11), (3 : Fin 11)), ((4 : Fin 11), (5 : Fin 11)), ((4 : Fin 11), (6 : Fin 11)), ((4 : Fin 11), (9 : Fin 11)), ((4 : Fin 11), (10 : Fin 11)), ((5 : Fin 11), (0 : Fin 11)), ((5 : Fin 11), (1 : Fin 11)), ((5 : Fin 11), (2 : Fin 11)), ((5 : Fin 11), (3 : Fin 11)), ((5 : Fin 11), (4 : Fin 11)), ((5 : Fin 11), (6 : Fin 11)), ((5 : Fin 11), (8 : Fin 11)), ((5 : Fin 11), (10 : Fin 11)), ((6 : Fin 11), (0 : Fin 11)), ((6 : Fin 11), (1 : Fin 11)), ((6 : Fin 11), (2 : Fin 11)), ((6 : Fin 11), (3 : Fin 11)), ((6 : Fin 11), (4 : Fin 11)), ((6 : Fin 11), (5 : Fin 11)), ((6 : Fin 11), (7 : Fin 11)), ((6 : Fin 11), (10 : Fin 11)), ((7 : Fin 11), (0 : Fin 11)), ((7 : Fin 11), (1 : Fin 11)), ((7 : Fin 11), (2 : Fin 11)), ((7 : Fin 11), (3 : Fin 11)), ((7 : Fin 11), (6 : Fin 11)), ((7 : Fin 11), (10 : Fin 11)), ((8 : Fin 11), (0 : Fin 11)), ((8 : Fin 11), (1 : Fin 11)), ((8 : Fin 11), (2 : Fin 11)), ((8 : Fin 11), (3 : Fin 11)), ((8 : Fin 11), (5 : Fin 11)), ((8 : Fin 11), (10 : Fin 11)), ((9 : Fin 11), (0 : Fin 11)), ((9 : Fin 11), (1 : Fin 11)), ((9 : Fin 11), (2 : Fin 11)), ((9 : Fin 11), (3 : Fin 11)), ((9 : Fin 11), (4 : Fin 11)), ((9 : Fin 11), (10 : Fin 11)), ((10 : Fin 11), (0 : Fin 11)), ((10 : Fin 11), (4 : Fin 11)), ((10 : Fin 11), (5 : Fin 11)), ((10 : Fin 11), (6 : Fin 11)), ((10 : Fin 11), (7 : Fin 11)), ((10 : Fin 11), (8 : Fin 11)), ((10 : Fin 11), (9 : Fin 11))]

theorem base3_0002_unknowns : base3_0002.unknownList = base3_0002_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0002_leaf : List (Row 11 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 4), 1), (.pos (.cap 5), 1),
    (.pos (.cap 6), 1), (.pos (.floor {3, 4} [0, 4, 5, 7]), 1), (.pos (.floor {3, 5} [0, 4, 6, 8]), 1),
    (.pos (.floor {4, 5} [0, 5, 6, 9]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 10]), 2), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 7, 8, 9]), 1),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 2), (.pos (.contact 0 3), 2),
    (.pos (.pair 1 6 (none : Option (Fin 11))), 1), (.pos (.pair 2 4 (none : Option (Fin 11))), 1), (.pos (.pair 2 5 (none : Option (Fin 11))), 1),
    (.pos (.pair 3 4 (none : Option (Fin 11))), 1), (.pos (.pair 3 5 (none : Option (Fin 11))), 1), (.pos (.pair 3 6 (none : Option (Fin 11))), 1),
    (.pos (.sees 4 0 [1, 10]), 1), (.pos (.sees 5 0 [1, 10]), 1), (.pos (.sees 6 1 [2, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0002_leafM : List (List ℕ) :=
  [[], [], [], [], [177], [337], [609], [], [1009], [], [], [], [], [], [], [], [], [], [1026], [1026], [1028]]

/-- The masks are those of the entries. -/
theorem base3_0002_leafM_ok : base3_0002_leafM = base3_0002_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0002_plainE : base3_0002.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0002_inj : Function.Injective base3_0002.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0002_ok : Leaf.okPart base3_0002 [] base3_0002_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0002_chunk0 : Leaf.unkPartM base3_0002_leaf base3_0002_leafM (List.take 32 base3_0002_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0002_chunk1 : Leaf.unkPartM base3_0002_leaf base3_0002_leafM (List.take 32 (List.drop 32 base3_0002_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0002_chunk2 : Leaf.unkPartM base3_0002_leaf base3_0002_leafM (List.take 32 (List.drop 64 base3_0002_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0002_rest : Leaf.restPart base3_0002 base3_0002_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0002_checked : Leaf.check base3_0002 [] base3_0002_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0002) (ok := base3_0002_leaf) (chunks := [(List.take 32 base3_0002_U), (List.take 32 (List.drop 32 base3_0002_U)), (List.take 32 (List.drop 64 base3_0002_U))]) base3_0002_ok rfl ?_ base3_0002_leafM_ok ?_ base3_0002_rest
  · rw [base3_0002_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0002_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0002_chunk1
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0002_chunk2

/-- The labels, the sizes of their classes and the ordered edge total of
representative 3. A private group that is empty is not listed. -/
def base3_0003 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 2}],
   [7, 4, 4, 4, 3, 2, 2, 2, 1, 3, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0003_nz : NeZero base3_0003.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0003_U : List (Fin base3_0003.n × Fin base3_0003.n) :=
  [((0 : Fin 11), (0 : Fin 11)), ((0 : Fin 11), (1 : Fin 11)), ((0 : Fin 11), (2 : Fin 11)), ((0 : Fin 11), (3 : Fin 11)), ((0 : Fin 11), (4 : Fin 11)), ((0 : Fin 11), (5 : Fin 11)), ((0 : Fin 11), (6 : Fin 11)), ((0 : Fin 11), (7 : Fin 11)), ((0 : Fin 11), (8 : Fin 11)), ((0 : Fin 11), (9 : Fin 11)), ((0 : Fin 11), (10 : Fin 11)), ((1 : Fin 11), (0 : Fin 11)), ((1 : Fin 11), (2 : Fin 11)), ((1 : Fin 11), (3 : Fin 11)), ((1 : Fin 11), (4 : Fin 11)), ((1 : Fin 11), (5 : Fin 11)), ((1 : Fin 11), (6 : Fin 11)), ((1 : Fin 11), (7 : Fin 11)), ((1 : Fin 11), (8 : Fin 11)), ((1 : Fin 11), (9 : Fin 11)), ((2 : Fin 11), (0 : Fin 11)), ((2 : Fin 11), (1 : Fin 11)), ((2 : Fin 11), (3 : Fin 11)), ((2 : Fin 11), (4 : Fin 11)), ((2 : Fin 11), (5 : Fin 11)), ((2 : Fin 11), (6 : Fin 11)), ((2 : Fin 11), (7 : Fin 11)), ((2 : Fin 11), (8 : Fin 11)), ((2 : Fin 11), (9 : Fin 11)), ((3 : Fin 11), (0 : Fin 11)), ((3 : Fin 11), (1 : Fin 11)), ((3 : Fin 11), (2 : Fin 11)), ((3 : Fin 11), (4 : Fin 11)), ((3 : Fin 11), (5 : Fin 11)), ((3 : Fin 11), (6 : Fin 11)), ((3 : Fin 11), (7 : Fin 11)), ((3 : Fin 11), (8 : Fin 11)), ((3 : Fin 11), (9 : Fin 11)), ((4 : Fin 11), (0 : Fin 11)), ((4 : Fin 11), (1 : Fin 11)), ((4 : Fin 11), (2 : Fin 11)), ((4 : Fin 11), (3 : Fin 11)), ((4 : Fin 11), (5 : Fin 11)), ((4 : Fin 11), (6 : Fin 11)), ((4 : Fin 11), (9 : Fin 11)), ((4 : Fin 11), (10 : Fin 11)), ((5 : Fin 11), (0 : Fin 11)), ((5 : Fin 11), (1 : Fin 11)), ((5 : Fin 11), (2 : Fin 11)), ((5 : Fin 11), (3 : Fin 11)), ((5 : Fin 11), (4 : Fin 11)), ((5 : Fin 11), (6 : Fin 11)), ((5 : Fin 11), (8 : Fin 11)), ((5 : Fin 11), (10 : Fin 11)), ((6 : Fin 11), (0 : Fin 11)), ((6 : Fin 11), (1 : Fin 11)), ((6 : Fin 11), (2 : Fin 11)), ((6 : Fin 11), (3 : Fin 11)), ((6 : Fin 11), (4 : Fin 11)), ((6 : Fin 11), (5 : Fin 11)), ((6 : Fin 11), (7 : Fin 11)), ((6 : Fin 11), (10 : Fin 11)), ((7 : Fin 11), (0 : Fin 11)), ((7 : Fin 11), (1 : Fin 11)), ((7 : Fin 11), (2 : Fin 11)), ((7 : Fin 11), (3 : Fin 11)), ((7 : Fin 11), (6 : Fin 11)), ((7 : Fin 11), (10 : Fin 11)), ((8 : Fin 11), (0 : Fin 11)), ((8 : Fin 11), (1 : Fin 11)), ((8 : Fin 11), (2 : Fin 11)), ((8 : Fin 11), (3 : Fin 11)), ((8 : Fin 11), (5 : Fin 11)), ((8 : Fin 11), (10 : Fin 11)), ((9 : Fin 11), (0 : Fin 11)), ((9 : Fin 11), (1 : Fin 11)), ((9 : Fin 11), (2 : Fin 11)), ((9 : Fin 11), (3 : Fin 11)), ((9 : Fin 11), (4 : Fin 11)), ((9 : Fin 11), (10 : Fin 11)), ((10 : Fin 11), (0 : Fin 11)), ((10 : Fin 11), (4 : Fin 11)), ((10 : Fin 11), (5 : Fin 11)), ((10 : Fin 11), (6 : Fin 11)), ((10 : Fin 11), (7 : Fin 11)), ((10 : Fin 11), (8 : Fin 11)), ((10 : Fin 11), (9 : Fin 11))]

theorem base3_0003_unknowns : base3_0003.unknownList = base3_0003_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0003_leaf : List (Row 11 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 4), 1), (.pos (.cap 5), 1),
    (.pos (.cap 6), 1), (.pos (.floor {3, 4} [0, 4, 5, 7]), 1), (.pos (.floor {3, 5} [0, 4, 6, 8]), 1),
    (.pos (.floor {4, 5} [0, 5, 6, 9]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 10]), 2), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 7, 8, 9]), 1),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 2), (.pos (.contact 0 3), 2),
    (.pos (.pair 1 4 (none : Option (Fin 11))), 1), (.pos (.pair 1 6 (none : Option (Fin 11))), 1), (.pos (.pair 2 4 (none : Option (Fin 11))), 1),
    (.pos (.pair 2 5 (none : Option (Fin 11))), 1), (.pos (.pair 2 6 (none : Option (Fin 11))), 1), (.pos (.pair 3 5 (none : Option (Fin 11))), 1),
    (.pos (.sees 4 2 [3, 10]), 1), (.pos (.sees 5 0 [1, 10]), 1), (.pos (.sees 6 2 [3, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0003_leafM : List (List ℕ) :=
  [[], [], [], [], [177], [337], [609], [], [1009], [], [], [], [], [], [], [], [], [], [1032], [1026], [1032]]

/-- The masks are those of the entries. -/
theorem base3_0003_leafM_ok : base3_0003_leafM = base3_0003_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0003_plainE : base3_0003.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0003_inj : Function.Injective base3_0003.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0003_ok : Leaf.okPart base3_0003 [] base3_0003_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0003_chunk0 : Leaf.unkPartM base3_0003_leaf base3_0003_leafM (List.take 32 base3_0003_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0003_chunk1 : Leaf.unkPartM base3_0003_leaf base3_0003_leafM (List.take 32 (List.drop 32 base3_0003_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0003_chunk2 : Leaf.unkPartM base3_0003_leaf base3_0003_leafM (List.take 32 (List.drop 64 base3_0003_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0003_rest : Leaf.restPart base3_0003 base3_0003_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0003_checked : Leaf.check base3_0003 [] base3_0003_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0003) (ok := base3_0003_leaf) (chunks := [(List.take 32 base3_0003_U), (List.take 32 (List.drop 32 base3_0003_U)), (List.take 32 (List.drop 64 base3_0003_U))]) base3_0003_ok rfl ?_ base3_0003_leafM_ok ?_ base3_0003_rest
  · rw [base3_0003_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0003_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0003_chunk1
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0003_chunk2

/-- The labels, the sizes of their classes and the ordered edge total of
representative 4. A private group that is empty is not listed. -/
def base3_0004 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {0, 1}, {0, 5}, {2, 5}, {3, 5}, {4, 5}, {0, 1, 2, 3}],
   [7, 4, 4, 4, 4, 3, 1, 1, 1, 1, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0004_nz : NeZero base3_0004.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0004_U : List (Fin base3_0004.n × Fin base3_0004.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (7 : Fin 12)), ((2 : Fin 12), (8 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (9 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (8 : Fin 12)), ((4 : Fin 12), (10 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (9 : Fin 12)), ((5 : Fin 12), (11 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (8 : Fin 12)), ((6 : Fin 12), (9 : Fin 12)), ((6 : Fin 12), (10 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (2 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (2 : Fin 12)), ((8 : Fin 12), (4 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (6 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (3 : Fin 12)), ((9 : Fin 12), (5 : Fin 12)), ((9 : Fin 12), (6 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (4 : Fin 12)), ((10 : Fin 12), (6 : Fin 12)), ((10 : Fin 12), (11 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (5 : Fin 12)), ((11 : Fin 12), (10 : Fin 12))]

theorem base3_0004_unknowns : base3_0004.unknownList = base3_0004_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0004_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {2} [0, 3]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 6]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 4), 1), (.pos (.nosilent 0 6 1 2), 1), (.pos (.sees 0 5 [7, 8, 9, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0004_leafM : List (List ℕ) :=
  [[], [9], [33], [], [], [], [], [], [1920]]

/-- The masks are those of the entries. -/
theorem base3_0004_leafM_ok : base3_0004_leafM = base3_0004_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0004_plainE : base3_0004.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0004_inj : Function.Injective base3_0004.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0004_ok : Leaf.okPart base3_0004 [] base3_0004_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0004_chunk0 : Leaf.unkPartM base3_0004_leaf base3_0004_leafM (List.take 32 base3_0004_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0004_chunk1 : Leaf.unkPartM base3_0004_leaf base3_0004_leafM (List.take 32 (List.drop 32 base3_0004_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0004_chunk2 : Leaf.unkPartM base3_0004_leaf base3_0004_leafM (List.take 32 (List.drop 64 base3_0004_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0004_rest : Leaf.restPart base3_0004 base3_0004_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0004_checked : Leaf.check base3_0004 [] base3_0004_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0004) (ok := base3_0004_leaf) (chunks := [(List.take 32 base3_0004_U), (List.take 32 (List.drop 32 base3_0004_U)), (List.take 32 (List.drop 64 base3_0004_U))]) base3_0004_ok rfl ?_ base3_0004_leafM_ok ?_ base3_0004_rest
  · rw [base3_0004_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0004_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0004_chunk1
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0004_chunk2

/-- The labels, the sizes of their classes and the ordered edge total of
representative 5. A private group that is empty is not listed. -/
def base3_0005 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {0, 1}, {2, 5}, {3, 5}, {4, 5}, {0, 1, 2, 3}],
   [7, 4, 4, 4, 4, 3, 1, 2, 1, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0005_nz : NeZero base3_0005.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0005_U : List (Fin base3_0005.n × Fin base3_0005.n) :=
  [((0 : Fin 11), (0 : Fin 11)), ((0 : Fin 11), (1 : Fin 11)), ((0 : Fin 11), (2 : Fin 11)), ((0 : Fin 11), (3 : Fin 11)), ((0 : Fin 11), (4 : Fin 11)), ((0 : Fin 11), (5 : Fin 11)), ((0 : Fin 11), (6 : Fin 11)), ((0 : Fin 11), (7 : Fin 11)), ((0 : Fin 11), (8 : Fin 11)), ((0 : Fin 11), (9 : Fin 11)), ((0 : Fin 11), (10 : Fin 11)), ((1 : Fin 11), (0 : Fin 11)), ((1 : Fin 11), (2 : Fin 11)), ((1 : Fin 11), (3 : Fin 11)), ((1 : Fin 11), (4 : Fin 11)), ((1 : Fin 11), (5 : Fin 11)), ((1 : Fin 11), (7 : Fin 11)), ((1 : Fin 11), (8 : Fin 11)), ((1 : Fin 11), (9 : Fin 11)), ((2 : Fin 11), (0 : Fin 11)), ((2 : Fin 11), (1 : Fin 11)), ((2 : Fin 11), (3 : Fin 11)), ((2 : Fin 11), (4 : Fin 11)), ((2 : Fin 11), (5 : Fin 11)), ((2 : Fin 11), (7 : Fin 11)), ((2 : Fin 11), (8 : Fin 11)), ((2 : Fin 11), (9 : Fin 11)), ((3 : Fin 11), (0 : Fin 11)), ((3 : Fin 11), (1 : Fin 11)), ((3 : Fin 11), (2 : Fin 11)), ((3 : Fin 11), (4 : Fin 11)), ((3 : Fin 11), (5 : Fin 11)), ((3 : Fin 11), (6 : Fin 11)), ((3 : Fin 11), (8 : Fin 11)), ((3 : Fin 11), (9 : Fin 11)), ((4 : Fin 11), (0 : Fin 11)), ((4 : Fin 11), (1 : Fin 11)), ((4 : Fin 11), (2 : Fin 11)), ((4 : Fin 11), (3 : Fin 11)), ((4 : Fin 11), (5 : Fin 11)), ((4 : Fin 11), (6 : Fin 11)), ((4 : Fin 11), (7 : Fin 11)), ((4 : Fin 11), (9 : Fin 11)), ((5 : Fin 11), (0 : Fin 11)), ((5 : Fin 11), (1 : Fin 11)), ((5 : Fin 11), (2 : Fin 11)), ((5 : Fin 11), (3 : Fin 11)), ((5 : Fin 11), (4 : Fin 11)), ((5 : Fin 11), (6 : Fin 11)), ((5 : Fin 11), (7 : Fin 11)), ((5 : Fin 11), (8 : Fin 11)), ((5 : Fin 11), (10 : Fin 11)), ((6 : Fin 11), (0 : Fin 11)), ((6 : Fin 11), (3 : Fin 11)), ((6 : Fin 11), (4 : Fin 11)), ((6 : Fin 11), (5 : Fin 11)), ((6 : Fin 11), (7 : Fin 11)), ((6 : Fin 11), (8 : Fin 11)), ((6 : Fin 11), (9 : Fin 11)), ((7 : Fin 11), (0 : Fin 11)), ((7 : Fin 11), (1 : Fin 11)), ((7 : Fin 11), (2 : Fin 11)), ((7 : Fin 11), (4 : Fin 11)), ((7 : Fin 11), (5 : Fin 11)), ((7 : Fin 11), (6 : Fin 11)), ((8 : Fin 11), (0 : Fin 11)), ((8 : Fin 11), (1 : Fin 11)), ((8 : Fin 11), (2 : Fin 11)), ((8 : Fin 11), (3 : Fin 11)), ((8 : Fin 11), (5 : Fin 11)), ((8 : Fin 11), (6 : Fin 11)), ((9 : Fin 11), (0 : Fin 11)), ((9 : Fin 11), (1 : Fin 11)), ((9 : Fin 11), (2 : Fin 11)), ((9 : Fin 11), (3 : Fin 11)), ((9 : Fin 11), (4 : Fin 11)), ((9 : Fin 11), (6 : Fin 11)), ((9 : Fin 11), (10 : Fin 11)), ((10 : Fin 11), (0 : Fin 11)), ((10 : Fin 11), (5 : Fin 11)), ((10 : Fin 11), (9 : Fin 11))]

theorem base3_0005_unknowns : base3_0005.unknownList = base3_0005_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0005_leaf : List (Row 11 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {1} [0, 2]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 6]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 3), 1),
    (.pos (.contact 0 4), 1), (.pos (.nosilent 0 6 1 2), 1), (.pos (.sees 0 5 [7, 8, 9]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0005_leafM : List (List ℕ) :=
  [[], [5], [33], [], [], [], [], [], [896]]

/-- The masks are those of the entries. -/
theorem base3_0005_leafM_ok : base3_0005_leafM = base3_0005_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0005_plainE : base3_0005.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0005_inj : Function.Injective base3_0005.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0005_ok : Leaf.okPart base3_0005 [] base3_0005_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0005_chunk0 : Leaf.unkPartM base3_0005_leaf base3_0005_leafM (List.take 32 base3_0005_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0005_chunk1 : Leaf.unkPartM base3_0005_leaf base3_0005_leafM (List.take 32 (List.drop 32 base3_0005_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0005_chunk2 : Leaf.unkPartM base3_0005_leaf base3_0005_leafM (List.take 32 (List.drop 64 base3_0005_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0005_rest : Leaf.restPart base3_0005 base3_0005_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0005_checked : Leaf.check base3_0005 [] base3_0005_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0005) (ok := base3_0005_leaf) (chunks := [(List.take 32 base3_0005_U), (List.take 32 (List.drop 32 base3_0005_U)), (List.take 32 (List.drop 64 base3_0005_U))]) base3_0005_ok rfl ?_ base3_0005_leafM_ok ?_ base3_0005_rest
  · rw [base3_0005_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0005_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0005_chunk1
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0005_chunk2

/-- The labels, the sizes of their classes and the ordered edge total of
representative 6. A private group that is empty is not listed. -/
def base3_0006 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {0, 1}, {2, 5}, {3, 5}, {4, 5}, {0, 1, 2, 3}],
   [7, 4, 4, 4, 4, 3, 1, 1, 1, 4, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0006_nz : NeZero base3_0006.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0006_U : List (Fin base3_0006.n × Fin base3_0006.n) :=
  [((0 : Fin 11), (0 : Fin 11)), ((0 : Fin 11), (1 : Fin 11)), ((0 : Fin 11), (2 : Fin 11)), ((0 : Fin 11), (3 : Fin 11)), ((0 : Fin 11), (4 : Fin 11)), ((0 : Fin 11), (5 : Fin 11)), ((0 : Fin 11), (6 : Fin 11)), ((0 : Fin 11), (7 : Fin 11)), ((0 : Fin 11), (8 : Fin 11)), ((0 : Fin 11), (9 : Fin 11)), ((0 : Fin 11), (10 : Fin 11)), ((1 : Fin 11), (0 : Fin 11)), ((1 : Fin 11), (2 : Fin 11)), ((1 : Fin 11), (3 : Fin 11)), ((1 : Fin 11), (4 : Fin 11)), ((1 : Fin 11), (5 : Fin 11)), ((1 : Fin 11), (7 : Fin 11)), ((1 : Fin 11), (8 : Fin 11)), ((1 : Fin 11), (9 : Fin 11)), ((2 : Fin 11), (0 : Fin 11)), ((2 : Fin 11), (1 : Fin 11)), ((2 : Fin 11), (3 : Fin 11)), ((2 : Fin 11), (4 : Fin 11)), ((2 : Fin 11), (5 : Fin 11)), ((2 : Fin 11), (7 : Fin 11)), ((2 : Fin 11), (8 : Fin 11)), ((2 : Fin 11), (9 : Fin 11)), ((3 : Fin 11), (0 : Fin 11)), ((3 : Fin 11), (1 : Fin 11)), ((3 : Fin 11), (2 : Fin 11)), ((3 : Fin 11), (4 : Fin 11)), ((3 : Fin 11), (5 : Fin 11)), ((3 : Fin 11), (6 : Fin 11)), ((3 : Fin 11), (8 : Fin 11)), ((3 : Fin 11), (9 : Fin 11)), ((4 : Fin 11), (0 : Fin 11)), ((4 : Fin 11), (1 : Fin 11)), ((4 : Fin 11), (2 : Fin 11)), ((4 : Fin 11), (3 : Fin 11)), ((4 : Fin 11), (5 : Fin 11)), ((4 : Fin 11), (6 : Fin 11)), ((4 : Fin 11), (7 : Fin 11)), ((4 : Fin 11), (9 : Fin 11)), ((5 : Fin 11), (0 : Fin 11)), ((5 : Fin 11), (1 : Fin 11)), ((5 : Fin 11), (2 : Fin 11)), ((5 : Fin 11), (3 : Fin 11)), ((5 : Fin 11), (4 : Fin 11)), ((5 : Fin 11), (6 : Fin 11)), ((5 : Fin 11), (7 : Fin 11)), ((5 : Fin 11), (8 : Fin 11)), ((5 : Fin 11), (10 : Fin 11)), ((6 : Fin 11), (0 : Fin 11)), ((6 : Fin 11), (3 : Fin 11)), ((6 : Fin 11), (4 : Fin 11)), ((6 : Fin 11), (5 : Fin 11)), ((6 : Fin 11), (7 : Fin 11)), ((6 : Fin 11), (8 : Fin 11)), ((6 : Fin 11), (9 : Fin 11)), ((7 : Fin 11), (0 : Fin 11)), ((7 : Fin 11), (1 : Fin 11)), ((7 : Fin 11), (2 : Fin 11)), ((7 : Fin 11), (4 : Fin 11)), ((7 : Fin 11), (5 : Fin 11)), ((7 : Fin 11), (6 : Fin 11)), ((8 : Fin 11), (0 : Fin 11)), ((8 : Fin 11), (1 : Fin 11)), ((8 : Fin 11), (2 : Fin 11)), ((8 : Fin 11), (3 : Fin 11)), ((8 : Fin 11), (5 : Fin 11)), ((8 : Fin 11), (6 : Fin 11)), ((9 : Fin 11), (0 : Fin 11)), ((9 : Fin 11), (1 : Fin 11)), ((9 : Fin 11), (2 : Fin 11)), ((9 : Fin 11), (3 : Fin 11)), ((9 : Fin 11), (4 : Fin 11)), ((9 : Fin 11), (6 : Fin 11)), ((9 : Fin 11), (10 : Fin 11)), ((10 : Fin 11), (0 : Fin 11)), ((10 : Fin 11), (5 : Fin 11)), ((10 : Fin 11), (9 : Fin 11))]

theorem base3_0006_unknowns : base3_0006.unknownList = base3_0006_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0006_leaf : List (Row 11 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor (∅ : Finset (Fin 6)) [0]), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 6]), 1),
    (.pos (.floor {4, 5} [0, 5, 9]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1), (.pos (.contact 0 4), 1), (.pos (.nosilent 0 6 1 2), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0006_leafM : List (List ℕ) :=
  [[], [1], [], [545], [], [], [], [], []]

/-- The masks are those of the entries. -/
theorem base3_0006_leafM_ok : base3_0006_leafM = base3_0006_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0006_plainE : base3_0006.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0006_inj : Function.Injective base3_0006.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0006_ok : Leaf.okPart base3_0006 [] base3_0006_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0006_chunk0 : Leaf.unkPartM base3_0006_leaf base3_0006_leafM (List.take 32 base3_0006_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0006_chunk1 : Leaf.unkPartM base3_0006_leaf base3_0006_leafM (List.take 32 (List.drop 32 base3_0006_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0006_chunk2 : Leaf.unkPartM base3_0006_leaf base3_0006_leafM (List.take 32 (List.drop 64 base3_0006_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0006_rest : Leaf.restPart base3_0006 base3_0006_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0006_checked : Leaf.check base3_0006 [] base3_0006_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0006) (ok := base3_0006_leaf) (chunks := [(List.take 32 base3_0006_U), (List.take 32 (List.drop 32 base3_0006_U)), (List.take 32 (List.drop 64 base3_0006_U))]) base3_0006_ok rfl ?_ base3_0006_leafM_ok ?_ base3_0006_rest
  · rw [base3_0006_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0006_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0006_chunk1
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0006_chunk2

/-- The labels, the sizes of their classes and the ordered edge total of
representative 7. A private group that is empty is not listed. -/
def base3_0007 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {0, 5}, {3, 5}, {4, 5}, {0, 1, 2}],
   [7, 4, 4, 4, 4, 3, 1, 2, 3, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0007_nz : NeZero base3_0007.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0007_U : List (Fin base3_0007.n × Fin base3_0007.n) :=
  [((0 : Fin 10), (0 : Fin 10)), ((0 : Fin 10), (1 : Fin 10)), ((0 : Fin 10), (2 : Fin 10)), ((0 : Fin 10), (3 : Fin 10)), ((0 : Fin 10), (4 : Fin 10)), ((0 : Fin 10), (5 : Fin 10)), ((0 : Fin 10), (6 : Fin 10)), ((0 : Fin 10), (7 : Fin 10)), ((0 : Fin 10), (8 : Fin 10)), ((0 : Fin 10), (9 : Fin 10)), ((1 : Fin 10), (0 : Fin 10)), ((1 : Fin 10), (2 : Fin 10)), ((1 : Fin 10), (3 : Fin 10)), ((1 : Fin 10), (4 : Fin 10)), ((1 : Fin 10), (5 : Fin 10)), ((1 : Fin 10), (7 : Fin 10)), ((1 : Fin 10), (8 : Fin 10)), ((2 : Fin 10), (0 : Fin 10)), ((2 : Fin 10), (1 : Fin 10)), ((2 : Fin 10), (3 : Fin 10)), ((2 : Fin 10), (4 : Fin 10)), ((2 : Fin 10), (5 : Fin 10)), ((2 : Fin 10), (6 : Fin 10)), ((2 : Fin 10), (7 : Fin 10)), ((2 : Fin 10), (8 : Fin 10)), ((3 : Fin 10), (0 : Fin 10)), ((3 : Fin 10), (1 : Fin 10)), ((3 : Fin 10), (2 : Fin 10)), ((3 : Fin 10), (4 : Fin 10)), ((3 : Fin 10), (5 : Fin 10)), ((3 : Fin 10), (6 : Fin 10)), ((3 : Fin 10), (7 : Fin 10)), ((3 : Fin 10), (8 : Fin 10)), ((4 : Fin 10), (0 : Fin 10)), ((4 : Fin 10), (1 : Fin 10)), ((4 : Fin 10), (2 : Fin 10)), ((4 : Fin 10), (3 : Fin 10)), ((4 : Fin 10), (5 : Fin 10)), ((4 : Fin 10), (6 : Fin 10)), ((4 : Fin 10), (8 : Fin 10)), ((4 : Fin 10), (9 : Fin 10)), ((5 : Fin 10), (0 : Fin 10)), ((5 : Fin 10), (1 : Fin 10)), ((5 : Fin 10), (2 : Fin 10)), ((5 : Fin 10), (3 : Fin 10)), ((5 : Fin 10), (4 : Fin 10)), ((5 : Fin 10), (6 : Fin 10)), ((5 : Fin 10), (7 : Fin 10)), ((5 : Fin 10), (9 : Fin 10)), ((6 : Fin 10), (0 : Fin 10)), ((6 : Fin 10), (2 : Fin 10)), ((6 : Fin 10), (3 : Fin 10)), ((6 : Fin 10), (4 : Fin 10)), ((6 : Fin 10), (5 : Fin 10)), ((7 : Fin 10), (0 : Fin 10)), ((7 : Fin 10), (1 : Fin 10)), ((7 : Fin 10), (2 : Fin 10)), ((7 : Fin 10), (3 : Fin 10)), ((7 : Fin 10), (5 : Fin 10)), ((7 : Fin 10), (9 : Fin 10)), ((8 : Fin 10), (0 : Fin 10)), ((8 : Fin 10), (1 : Fin 10)), ((8 : Fin 10), (2 : Fin 10)), ((8 : Fin 10), (3 : Fin 10)), ((8 : Fin 10), (4 : Fin 10)), ((8 : Fin 10), (9 : Fin 10)), ((9 : Fin 10), (0 : Fin 10)), ((9 : Fin 10), (4 : Fin 10)), ((9 : Fin 10), (5 : Fin 10)), ((9 : Fin 10), (7 : Fin 10)), ((9 : Fin 10), (8 : Fin 10))]

theorem base3_0007_unknowns : base3_0007.unknownList = base3_0007_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0007_leaf : List (Row 10 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {0} [0, 1]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 9]), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.contact 0 4), 1), (.pos (.sees 0 5 [6, 7, 8]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0007_leafM : List (List ℕ) :=
  [[], [3], [33], [], [], [], [], [448]]

/-- The masks are those of the entries. -/
theorem base3_0007_leafM_ok : base3_0007_leafM = base3_0007_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0007_plainE : base3_0007.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0007_inj : Function.Injective base3_0007.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0007_ok : Leaf.okPart base3_0007 [] base3_0007_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0007_chunk0 : Leaf.unkPartM base3_0007_leaf base3_0007_leafM (List.take 32 base3_0007_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0007_chunk1 : Leaf.unkPartM base3_0007_leaf base3_0007_leafM (List.take 32 (List.drop 32 base3_0007_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0007_chunk2 : Leaf.unkPartM base3_0007_leaf base3_0007_leafM (List.take 32 (List.drop 64 base3_0007_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0007_rest : Leaf.restPart base3_0007 base3_0007_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0007_checked : Leaf.check base3_0007 [] base3_0007_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0007) (ok := base3_0007_leaf) (chunks := [(List.take 32 base3_0007_U), (List.take 32 (List.drop 32 base3_0007_U)), (List.take 32 (List.drop 64 base3_0007_U))]) base3_0007_ok rfl ?_ base3_0007_leafM_ok ?_ base3_0007_rest
  · rw [base3_0007_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0007_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0007_chunk1
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0007_chunk2

/-- The labels, the sizes of their classes and the ordered edge total of
representative 8. A private group that is empty is not listed. -/
def base3_0008 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {3, 5}, {4, 5}, {0, 1, 2}],
   [7, 4, 4, 4, 4, 3, 3, 3, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0008_nz : NeZero base3_0008.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0008_U : List (Fin base3_0008.n × Fin base3_0008.n) :=
  [((0 : Fin 9), (0 : Fin 9)), ((0 : Fin 9), (1 : Fin 9)), ((0 : Fin 9), (2 : Fin 9)), ((0 : Fin 9), (3 : Fin 9)), ((0 : Fin 9), (4 : Fin 9)), ((0 : Fin 9), (5 : Fin 9)), ((0 : Fin 9), (6 : Fin 9)), ((0 : Fin 9), (7 : Fin 9)), ((0 : Fin 9), (8 : Fin 9)), ((1 : Fin 9), (0 : Fin 9)), ((1 : Fin 9), (2 : Fin 9)), ((1 : Fin 9), (3 : Fin 9)), ((1 : Fin 9), (4 : Fin 9)), ((1 : Fin 9), (5 : Fin 9)), ((1 : Fin 9), (6 : Fin 9)), ((1 : Fin 9), (7 : Fin 9)), ((2 : Fin 9), (0 : Fin 9)), ((2 : Fin 9), (1 : Fin 9)), ((2 : Fin 9), (3 : Fin 9)), ((2 : Fin 9), (4 : Fin 9)), ((2 : Fin 9), (5 : Fin 9)), ((2 : Fin 9), (6 : Fin 9)), ((2 : Fin 9), (7 : Fin 9)), ((3 : Fin 9), (0 : Fin 9)), ((3 : Fin 9), (1 : Fin 9)), ((3 : Fin 9), (2 : Fin 9)), ((3 : Fin 9), (4 : Fin 9)), ((3 : Fin 9), (5 : Fin 9)), ((3 : Fin 9), (6 : Fin 9)), ((3 : Fin 9), (7 : Fin 9)), ((4 : Fin 9), (0 : Fin 9)), ((4 : Fin 9), (1 : Fin 9)), ((4 : Fin 9), (2 : Fin 9)), ((4 : Fin 9), (3 : Fin 9)), ((4 : Fin 9), (5 : Fin 9)), ((4 : Fin 9), (7 : Fin 9)), ((4 : Fin 9), (8 : Fin 9)), ((5 : Fin 9), (0 : Fin 9)), ((5 : Fin 9), (1 : Fin 9)), ((5 : Fin 9), (2 : Fin 9)), ((5 : Fin 9), (3 : Fin 9)), ((5 : Fin 9), (4 : Fin 9)), ((5 : Fin 9), (6 : Fin 9)), ((5 : Fin 9), (8 : Fin 9)), ((6 : Fin 9), (0 : Fin 9)), ((6 : Fin 9), (1 : Fin 9)), ((6 : Fin 9), (2 : Fin 9)), ((6 : Fin 9), (3 : Fin 9)), ((6 : Fin 9), (5 : Fin 9)), ((6 : Fin 9), (8 : Fin 9)), ((7 : Fin 9), (0 : Fin 9)), ((7 : Fin 9), (1 : Fin 9)), ((7 : Fin 9), (2 : Fin 9)), ((7 : Fin 9), (3 : Fin 9)), ((7 : Fin 9), (4 : Fin 9)), ((7 : Fin 9), (8 : Fin 9)), ((8 : Fin 9), (0 : Fin 9)), ((8 : Fin 9), (4 : Fin 9)), ((8 : Fin 9), (5 : Fin 9)), ((8 : Fin 9), (6 : Fin 9)), ((8 : Fin 9), (7 : Fin 9))]

theorem base3_0008_unknowns : base3_0008.unknownList = base3_0008_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0008_leaf : List (Row 9 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3, 5} [0, 4, 6]), 1), (.pos (.floor {4, 5} [0, 5, 7]), 1),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 8]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0008_leafM : List (List ℕ) :=
  [[], [81], [161], [], [], [], []]

/-- The masks are those of the entries. -/
theorem base3_0008_leafM_ok : base3_0008_leafM = base3_0008_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0008_plainE : base3_0008.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0008_inj : Function.Injective base3_0008.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0008_ok : Leaf.okPart base3_0008 [] base3_0008_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0008_chunk0 : Leaf.unkPartM base3_0008_leaf base3_0008_leafM (List.take 32 base3_0008_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0008_chunk1 : Leaf.unkPartM base3_0008_leaf base3_0008_leafM (List.take 32 (List.drop 32 base3_0008_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0008_rest : Leaf.restPart base3_0008 base3_0008_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0008_checked : Leaf.check base3_0008 [] base3_0008_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0008) (ok := base3_0008_leaf) (chunks := [(List.take 32 base3_0008_U), (List.take 32 (List.drop 32 base3_0008_U))]) base3_0008_ok rfl ?_ base3_0008_leafM_ok ?_ base3_0008_rest
  · rw [base3_0008_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0008_chunk0
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0008_chunk1

/-- The labels, the sizes of their classes and the ordered edge total of
representative 9. A private group that is empty is not listed. -/
def base3_0009 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {3, 5}, {4, 5}, {0, 1, 2}],
   [7, 4, 4, 4, 4, 3, 2, 4, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0009_nz : NeZero base3_0009.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0009_U : List (Fin base3_0009.n × Fin base3_0009.n) :=
  [((0 : Fin 9), (0 : Fin 9)), ((0 : Fin 9), (1 : Fin 9)), ((0 : Fin 9), (2 : Fin 9)), ((0 : Fin 9), (3 : Fin 9)), ((0 : Fin 9), (4 : Fin 9)), ((0 : Fin 9), (5 : Fin 9)), ((0 : Fin 9), (6 : Fin 9)), ((0 : Fin 9), (7 : Fin 9)), ((0 : Fin 9), (8 : Fin 9)), ((1 : Fin 9), (0 : Fin 9)), ((1 : Fin 9), (2 : Fin 9)), ((1 : Fin 9), (3 : Fin 9)), ((1 : Fin 9), (4 : Fin 9)), ((1 : Fin 9), (5 : Fin 9)), ((1 : Fin 9), (6 : Fin 9)), ((1 : Fin 9), (7 : Fin 9)), ((2 : Fin 9), (0 : Fin 9)), ((2 : Fin 9), (1 : Fin 9)), ((2 : Fin 9), (3 : Fin 9)), ((2 : Fin 9), (4 : Fin 9)), ((2 : Fin 9), (5 : Fin 9)), ((2 : Fin 9), (6 : Fin 9)), ((2 : Fin 9), (7 : Fin 9)), ((3 : Fin 9), (0 : Fin 9)), ((3 : Fin 9), (1 : Fin 9)), ((3 : Fin 9), (2 : Fin 9)), ((3 : Fin 9), (4 : Fin 9)), ((3 : Fin 9), (5 : Fin 9)), ((3 : Fin 9), (6 : Fin 9)), ((3 : Fin 9), (7 : Fin 9)), ((4 : Fin 9), (0 : Fin 9)), ((4 : Fin 9), (1 : Fin 9)), ((4 : Fin 9), (2 : Fin 9)), ((4 : Fin 9), (3 : Fin 9)), ((4 : Fin 9), (5 : Fin 9)), ((4 : Fin 9), (7 : Fin 9)), ((4 : Fin 9), (8 : Fin 9)), ((5 : Fin 9), (0 : Fin 9)), ((5 : Fin 9), (1 : Fin 9)), ((5 : Fin 9), (2 : Fin 9)), ((5 : Fin 9), (3 : Fin 9)), ((5 : Fin 9), (4 : Fin 9)), ((5 : Fin 9), (6 : Fin 9)), ((5 : Fin 9), (8 : Fin 9)), ((6 : Fin 9), (0 : Fin 9)), ((6 : Fin 9), (1 : Fin 9)), ((6 : Fin 9), (2 : Fin 9)), ((6 : Fin 9), (3 : Fin 9)), ((6 : Fin 9), (5 : Fin 9)), ((6 : Fin 9), (8 : Fin 9)), ((7 : Fin 9), (0 : Fin 9)), ((7 : Fin 9), (1 : Fin 9)), ((7 : Fin 9), (2 : Fin 9)), ((7 : Fin 9), (3 : Fin 9)), ((7 : Fin 9), (4 : Fin 9)), ((7 : Fin 9), (8 : Fin 9)), ((8 : Fin 9), (0 : Fin 9)), ((8 : Fin 9), (4 : Fin 9)), ((8 : Fin 9), (5 : Fin 9)), ((8 : Fin 9), (6 : Fin 9)), ((8 : Fin 9), (7 : Fin 9))]

theorem base3_0009_unknowns : base3_0009.unknownList = base3_0009_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0009_leaf : List (Row 9 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3, 5} [0, 4, 6]), 1), (.pos (.floor {4, 5} [0, 5, 7]), 1),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 8]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0009_leafM : List (List ℕ) :=
  [[], [81], [161], [], [], [], []]

/-- The masks are those of the entries. -/
theorem base3_0009_leafM_ok : base3_0009_leafM = base3_0009_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0009_plainE : base3_0009.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0009_inj : Function.Injective base3_0009.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0009_ok : Leaf.okPart base3_0009 [] base3_0009_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0009_chunk0 : Leaf.unkPartM base3_0009_leaf base3_0009_leafM (List.take 32 base3_0009_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0009_chunk1 : Leaf.unkPartM base3_0009_leaf base3_0009_leafM (List.take 32 (List.drop 32 base3_0009_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0009_rest : Leaf.restPart base3_0009 base3_0009_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0009_checked : Leaf.check base3_0009 [] base3_0009_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0009) (ok := base3_0009_leaf) (chunks := [(List.take 32 base3_0009_U), (List.take 32 (List.drop 32 base3_0009_U))]) base3_0009_ok rfl ?_ base3_0009_leafM_ok ?_ base3_0009_rest
  · rw [base3_0009_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0009_chunk0
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0009_chunk1

/-- The labels, the sizes of their classes and the ordered edge total of
representative 10. A private group that is empty is not listed. -/
def base3_0010 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {0, 4}, {0, 5}, {1, 5}, {2, 5}, {3, 5}, {4, 5}, {0, 1, 2, 3}],
   [7, 4, 4, 4, 4, 3, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0010_nz : NeZero base3_0010.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0010_U : List (Fin base3_0010.n × Fin base3_0010.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (12 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (11 : Fin 13))]

theorem base3_0010_unknowns : base3_0010.unknownList = base3_0010_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0010_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 1), 1), (.pos (.floor {4} [0, 5]), 2),
    (.pos (.floor {0, 1} [0, 1, 2]), 1), (.pos (.floor {0, 2} [0, 1, 3]), 1), (.pos (.floor {0, 3} [0, 1, 4]), 1),
    (.pos (.floor {0, 4} [0, 1, 5, 6]), 1), (.pos (.contact 0 2), 2), (.pos (.contact 0 3), 2),
    (.pos (.contact 0 4), 2), (.pos (.nosilent 0 6 1 5), 2), (.pos (.sees 0 5 [7, 8, 9, 10, 11]), 3),
    (.pos (.sees 1 5 [7, 8, 9, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0010_leafM : List (List ℕ) :=
  [[], [], [33], [7], [11], [19], [99], [], [], [], [], [3968], [3968]]

/-- The masks are those of the entries. -/
theorem base3_0010_leafM_ok : base3_0010_leafM = base3_0010_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0010_plainE : base3_0010.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0010_inj : Function.Injective base3_0010.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0010_ok : Leaf.okPart base3_0010 [] base3_0010_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0010_chunk0 : Leaf.unkPartM base3_0010_leaf base3_0010_leafM (List.take 32 base3_0010_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0010_chunk1 : Leaf.unkPartM base3_0010_leaf base3_0010_leafM (List.take 32 (List.drop 32 base3_0010_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0010_chunk2 : Leaf.unkPartM base3_0010_leaf base3_0010_leafM (List.take 32 (List.drop 64 base3_0010_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_0010_chunk3 : Leaf.unkPartM base3_0010_leaf base3_0010_leafM (List.take 32 (List.drop 96 base3_0010_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0010_rest : Leaf.restPart base3_0010 base3_0010_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0010_checked : Leaf.check base3_0010 [] base3_0010_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0010) (ok := base3_0010_leaf) (chunks := [(List.take 32 base3_0010_U), (List.take 32 (List.drop 32 base3_0010_U)), (List.take 32 (List.drop 64 base3_0010_U)), (List.take 32 (List.drop 96 base3_0010_U))]) base3_0010_ok rfl ?_ base3_0010_leafM_ok ?_ base3_0010_rest
  · rw [base3_0010_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0010_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0010_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0010_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0010_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11. A private group that is empty is not listed. -/
def base3_0011 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {0, 4}, {1, 5}, {2, 5}, {3, 5}, {4, 5}, {0, 1, 2, 3}],
   [7, 4, 4, 4, 4, 3, 1, 2, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0011_nz : NeZero base3_0011.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0011_U : List (Fin base3_0011.n × Fin base3_0011.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (7 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (8 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (9 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (8 : Fin 12)), ((4 : Fin 12), (10 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (9 : Fin 12)), ((5 : Fin 12), (11 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (8 : Fin 12)), ((6 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (1 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (2 : Fin 12)), ((8 : Fin 12), (4 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (6 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (3 : Fin 12)), ((9 : Fin 12), (5 : Fin 12)), ((9 : Fin 12), (6 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (4 : Fin 12)), ((10 : Fin 12), (11 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (5 : Fin 12)), ((11 : Fin 12), (10 : Fin 12))]

theorem base3_0011_unknowns : base3_0011.unknownList = base3_0011_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0011_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 1), 1), (.pos (.floor {4} [0, 5]), 2),
    (.pos (.floor {0, 1} [0, 1, 2]), 1), (.pos (.floor {0, 2} [0, 1, 3]), 1), (.pos (.floor {0, 3} [0, 1, 4]), 1),
    (.pos (.floor {0, 4} [0, 1, 5, 6]), 1), (.pos (.contact 0 2), 2), (.pos (.contact 0 3), 2),
    (.pos (.contact 0 4), 2), (.pos (.nosilent 0 6 1 5), 2), (.pos (.sees 0 5 [7, 8, 9, 10]), 3),
    (.pos (.sees 1 5 [7, 8, 9, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0011_leafM : List (List ℕ) :=
  [[], [], [33], [7], [11], [19], [99], [], [], [], [], [1920], [1920]]

/-- The masks are those of the entries. -/
theorem base3_0011_leafM_ok : base3_0011_leafM = base3_0011_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0011_plainE : base3_0011.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0011_inj : Function.Injective base3_0011.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0011_ok : Leaf.okPart base3_0011 [] base3_0011_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0011_chunk0 : Leaf.unkPartM base3_0011_leaf base3_0011_leafM (List.take 32 base3_0011_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0011_chunk1 : Leaf.unkPartM base3_0011_leaf base3_0011_leafM (List.take 32 (List.drop 32 base3_0011_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0011_chunk2 : Leaf.unkPartM base3_0011_leaf base3_0011_leafM (List.take 32 (List.drop 64 base3_0011_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0011_rest : Leaf.restPart base3_0011 base3_0011_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0011_checked : Leaf.check base3_0011 [] base3_0011_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0011) (ok := base3_0011_leaf) (chunks := [(List.take 32 base3_0011_U), (List.take 32 (List.drop 32 base3_0011_U)), (List.take 32 (List.drop 64 base3_0011_U))]) base3_0011_ok rfl ?_ base3_0011_leafM_ok ?_ base3_0011_rest
  · rw [base3_0011_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0011_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0011_chunk1
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0011_chunk2

/-- The labels, the sizes of their classes and the ordered edge total of
representative 12. A private group that is empty is not listed. -/
def base3_0012 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {0, 4}, {1, 5}, {2, 5}, {3, 5}, {4, 5}, {0, 1, 2, 3}],
   [7, 4, 4, 4, 4, 3, 1, 1, 1, 1, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0012_nz : NeZero base3_0012.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0012_U : List (Fin base3_0012.n × Fin base3_0012.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (7 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (8 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (9 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (8 : Fin 12)), ((4 : Fin 12), (10 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (9 : Fin 12)), ((5 : Fin 12), (11 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (8 : Fin 12)), ((6 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (1 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (2 : Fin 12)), ((8 : Fin 12), (4 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (6 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (3 : Fin 12)), ((9 : Fin 12), (5 : Fin 12)), ((9 : Fin 12), (6 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (4 : Fin 12)), ((10 : Fin 12), (11 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (5 : Fin 12)), ((11 : Fin 12), (10 : Fin 12))]

theorem base3_0012_unknowns : base3_0012.unknownList = base3_0012_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0012_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 1), 1), (.pos (.floor {4} [0, 5]), 2),
    (.pos (.floor {0, 1} [0, 1, 2]), 1), (.pos (.floor {0, 2} [0, 1, 3]), 1), (.pos (.floor {0, 3} [0, 1, 4]), 1),
    (.pos (.floor {0, 4} [0, 1, 5, 6]), 1), (.pos (.contact 0 2), 2), (.pos (.contact 0 3), 2),
    (.pos (.contact 0 4), 2), (.pos (.nosilent 0 6 1 5), 2), (.pos (.sees 0 5 [7, 8, 9, 10]), 3),
    (.pos (.sees 1 5 [7, 8, 9, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0012_leafM : List (List ℕ) :=
  [[], [], [33], [7], [11], [19], [99], [], [], [], [], [1920], [1920]]

/-- The masks are those of the entries. -/
theorem base3_0012_leafM_ok : base3_0012_leafM = base3_0012_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0012_plainE : base3_0012.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0012_inj : Function.Injective base3_0012.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0012_ok : Leaf.okPart base3_0012 [] base3_0012_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0012_chunk0 : Leaf.unkPartM base3_0012_leaf base3_0012_leafM (List.take 32 base3_0012_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0012_chunk1 : Leaf.unkPartM base3_0012_leaf base3_0012_leafM (List.take 32 (List.drop 32 base3_0012_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0012_chunk2 : Leaf.unkPartM base3_0012_leaf base3_0012_leafM (List.take 32 (List.drop 64 base3_0012_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0012_rest : Leaf.restPart base3_0012 base3_0012_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0012_checked : Leaf.check base3_0012 [] base3_0012_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0012) (ok := base3_0012_leaf) (chunks := [(List.take 32 base3_0012_U), (List.take 32 (List.drop 32 base3_0012_U)), (List.take 32 (List.drop 64 base3_0012_U))]) base3_0012_ok rfl ?_ base3_0012_leafM_ok ?_ base3_0012_rest
  · rw [base3_0012_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0012_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0012_chunk1
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0012_chunk2

/-- The labels, the sizes of their classes and the ordered edge total of
representative 13. A private group that is empty is not listed. -/
def base3_0013 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {0, 5}, {1, 5}, {2, 5}, {3, 5}, {4, 5}, {0, 1, 2, 3}],
   [7, 4, 4, 4, 4, 3, 1, 1, 1, 1, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0013_nz : NeZero base3_0013.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0013_U : List (Fin base3_0013.n × Fin base3_0013.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (7 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (8 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (9 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (8 : Fin 12)), ((4 : Fin 12), (10 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (9 : Fin 12)), ((5 : Fin 12), (11 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (1 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (2 : Fin 12)), ((8 : Fin 12), (4 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (3 : Fin 12)), ((9 : Fin 12), (5 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (4 : Fin 12)), ((10 : Fin 12), (11 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (5 : Fin 12)), ((11 : Fin 12), (10 : Fin 12))]

theorem base3_0013_unknowns : base3_0013.unknownList = base3_0013_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0013_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor (∅ : Finset (Fin 6)) [0]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.contact 0 4), 1), (.pos (.sees 0 5 [6, 7, 8, 9, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0013_leafM : List (List ℕ) :=
  [[], [1], [33], [], [], [], [], [1984]]

/-- The masks are those of the entries. -/
theorem base3_0013_leafM_ok : base3_0013_leafM = base3_0013_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0013_plainE : base3_0013.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0013_inj : Function.Injective base3_0013.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0013_ok : Leaf.okPart base3_0013 [] base3_0013_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0013_chunk0 : Leaf.unkPartM base3_0013_leaf base3_0013_leafM (List.take 32 base3_0013_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0013_chunk1 : Leaf.unkPartM base3_0013_leaf base3_0013_leafM (List.take 32 (List.drop 32 base3_0013_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0013_chunk2 : Leaf.unkPartM base3_0013_leaf base3_0013_leafM (List.take 32 (List.drop 64 base3_0013_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0013_rest : Leaf.restPart base3_0013 base3_0013_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0013_checked : Leaf.check base3_0013 [] base3_0013_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0013) (ok := base3_0013_leaf) (chunks := [(List.take 32 base3_0013_U), (List.take 32 (List.drop 32 base3_0013_U)), (List.take 32 (List.drop 64 base3_0013_U))]) base3_0013_ok rfl ?_ base3_0013_leafM_ok ?_ base3_0013_rest
  · rw [base3_0013_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0013_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0013_chunk1
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0013_chunk2

end Erdos151
