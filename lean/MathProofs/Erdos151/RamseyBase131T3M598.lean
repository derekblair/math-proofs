import MathProofs.Erdos151.RamseyClassFast

/-! Representatives 11960 to 11979 of the count triple (7, 19, 37) at 131 edges.
Every representative is a configuration with one leaf whose certificate the kernel
checks in parts: the entries, the unknowns in chunks (by the values of their positions and
the bit masks of their lists), and the remaining conditions. The unknowns are listed once;
the chunks are cuts of that list. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11960. A private group that is empty is not listed. -/
def base3_11960 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {1, 3}, {2, 4}, {3, 5}, {4, 5}, {1, 4, 5}, {2, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11960_nz : NeZero base3_11960.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11960_U : List (Fin base3_11960.n × Fin base3_11960.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (9 : Fin 15))]

theorem base3_11960_unknowns : base3_11960.unknownList = base3_11960_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11960_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 4), 1), (.pos (.floor {0} [0, 1]), 1),
    (.pos (.floor {0, 3} [0, 1, 4, 7]), 1), (.pos (.floor {1, 3} [0, 2, 4, 9]), 1), (.pos (.floor {3, 5} [0, 4, 6, 11]), 1),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 2), (.pos (.contact 0 5), 1),
    (.pos (.nosilent 0 7 1 4), 1), (.pos (.nosilent 0 9 2 4), 1), (.pos (.pair 3 4 (none : Option (Fin 15))), 1),
    (.pos (.sees 0 4 [5, 8, 10, 12, 13, 14]), 1), (.pos (.sees 0 5 [6, 11, 12, 13, 14]), 1), (.pos (.sees 4 4 [5, 8, 10, 12, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11960_leafM : List (List ℕ) :=
  [[], [], [3], [147], [533], [2129], [], [], [], [], [], [], [29984], [30784], [29984]]

/-- The masks are those of the entries. -/
theorem base3_11960_leafM_ok : base3_11960_leafM = base3_11960_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11960_plainE : base3_11960.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11960_inj : Function.Injective base3_11960.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11960_ok : Leaf.okPart base3_11960 [] base3_11960_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11960_chunk0 : Leaf.unkPartM base3_11960_leaf base3_11960_leafM (List.take 32 base3_11960_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11960_chunk1 : Leaf.unkPartM base3_11960_leaf base3_11960_leafM (List.take 32 (List.drop 32 base3_11960_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11960_chunk2 : Leaf.unkPartM base3_11960_leaf base3_11960_leafM (List.take 32 (List.drop 64 base3_11960_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11960_chunk3 : Leaf.unkPartM base3_11960_leaf base3_11960_leafM (List.take 32 (List.drop 96 base3_11960_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_11960_chunk4 : Leaf.unkPartM base3_11960_leaf base3_11960_leafM (List.take 32 (List.drop 128 base3_11960_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11960_rest : Leaf.restPart base3_11960 base3_11960_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11960_checked : Leaf.check base3_11960 [] base3_11960_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11960) (ok := base3_11960_leaf) (chunks := [(List.take 32 base3_11960_U), (List.take 32 (List.drop 32 base3_11960_U)), (List.take 32 (List.drop 64 base3_11960_U)), (List.take 32 (List.drop 96 base3_11960_U)), (List.take 32 (List.drop 128 base3_11960_U))]) base3_11960_ok rfl ?_ base3_11960_leafM_ok ?_ base3_11960_rest
  · rw [base3_11960_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11960_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11960_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11960_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11960_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11960_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11961. A private group that is empty is not listed. -/
def base3_11961 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {1, 3}, {2, 5}, {3, 4}, {1, 4, 5}, {2, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 2, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11961_nz : NeZero base3_11961.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11961_U : List (Fin base3_11961.n × Fin base3_11961.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base3_11961_unknowns : base3_11961.unknownList = base3_11961_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11961_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 4), 1), (.pos (.paircap 3 6), 1),
    (.pos (.paircap 8 9), 1), (.pos (.floor {0, 3} [0, 1, 4, 7]), 1), (.pos (.floor {1, 3} [0, 2, 4, 9]), 1),
    (.pos (.floor {2, 5} [0, 3, 6, 10]), 1), (.pos (.floor {3, 4} [0, 4, 5, 11]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 4), 1),
    (.pos (.nosilent 0 9 2 4), 1), (.pos (.pair 3 4 (none : Option (Fin 14))), 1), (.pos (.sees 0 4 [5, 8, 11, 12, 13]), 1),
    (.pos (.sees 0 5 [6, 10, 12, 13]), 1), (.pos (.sees 4 5 [6, 10, 12, 13]), 1), (.pos (.sees 8 3 [4, 7, 9, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11961_leafM : List (List ℕ) :=
  [[], [], [], [], [147], [533], [1097], [2097], [], [], [], [], [], [], [14624], [13376], [13376], [2704]]

/-- The masks are those of the entries. -/
theorem base3_11961_leafM_ok : base3_11961_leafM = base3_11961_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11961_plainE : base3_11961.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11961_inj : Function.Injective base3_11961.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11961_ok : Leaf.okPart base3_11961 [] base3_11961_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11961_chunk0 : Leaf.unkPartM base3_11961_leaf base3_11961_leafM (List.take 32 base3_11961_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11961_chunk1 : Leaf.unkPartM base3_11961_leaf base3_11961_leafM (List.take 32 (List.drop 32 base3_11961_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11961_chunk2 : Leaf.unkPartM base3_11961_leaf base3_11961_leafM (List.take 32 (List.drop 64 base3_11961_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11961_chunk3 : Leaf.unkPartM base3_11961_leaf base3_11961_leafM (List.take 32 (List.drop 96 base3_11961_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11961_rest : Leaf.restPart base3_11961 base3_11961_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11961_checked : Leaf.check base3_11961 [] base3_11961_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11961) (ok := base3_11961_leaf) (chunks := [(List.take 32 base3_11961_U), (List.take 32 (List.drop 32 base3_11961_U)), (List.take 32 (List.drop 64 base3_11961_U)), (List.take 32 (List.drop 96 base3_11961_U))]) base3_11961_ok rfl ?_ base3_11961_leafM_ok ?_ base3_11961_rest
  · rw [base3_11961_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11961_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11961_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11961_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11961_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11962. A private group that is empty is not listed. -/
def base3_11962 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {1, 3}, {2, 5}, {3, 4}, {3, 5}, {1, 4, 5}, {2, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11962_nz : NeZero base3_11962.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11962_U : List (Fin base3_11962.n × Fin base3_11962.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (9 : Fin 15))]

theorem base3_11962_unknowns : base3_11962.unknownList = base3_11962_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11962_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 4), 1),
    (.pos (.cap 7), 1), (.pos (.floor {0, 2} [0, 1, 3]), 1), (.pos (.floor {3, 5} [0, 4, 6, 12]), 1),
    (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 9]), 1), (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 7, 8, 11]), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 4), 1), (.pos (.nosilent 0 9 2 4), 1),
    (.pos (.sees 0 4 [5, 8, 11, 13, 14]), 1), (.pos (.sees 0 5 [6, 10, 12, 13, 14]), 1), (.pos (.sees 1 5 [6, 10, 12, 13, 14]), 1),
    (.pos (.sees 4 2 [3, 10, 14]), 1), (.pos (.sees 7 2 [3, 10, 14]), 1), (.pos (.sees 13 3 [4, 7, 9, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11962_leafM : List (List ℕ) :=
  [[], [], [], [], [11], [4177], [663], [2483], [], [], [], [], [26912], [29760], [29760], [17416], [17416], [6800]]

/-- The masks are those of the entries. -/
theorem base3_11962_leafM_ok : base3_11962_leafM = base3_11962_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11962_plainE : base3_11962.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11962_inj : Function.Injective base3_11962.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11962_ok : Leaf.okPart base3_11962 [] base3_11962_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11962_chunk0 : Leaf.unkPartM base3_11962_leaf base3_11962_leafM (List.take 32 base3_11962_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11962_chunk1 : Leaf.unkPartM base3_11962_leaf base3_11962_leafM (List.take 32 (List.drop 32 base3_11962_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11962_chunk2 : Leaf.unkPartM base3_11962_leaf base3_11962_leafM (List.take 32 (List.drop 64 base3_11962_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11962_chunk3 : Leaf.unkPartM base3_11962_leaf base3_11962_leafM (List.take 32 (List.drop 96 base3_11962_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_11962_chunk4 : Leaf.unkPartM base3_11962_leaf base3_11962_leafM (List.take 32 (List.drop 128 base3_11962_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11962_rest : Leaf.restPart base3_11962 base3_11962_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11962_checked : Leaf.check base3_11962 [] base3_11962_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11962) (ok := base3_11962_leaf) (chunks := [(List.take 32 base3_11962_U), (List.take 32 (List.drop 32 base3_11962_U)), (List.take 32 (List.drop 64 base3_11962_U)), (List.take 32 (List.drop 96 base3_11962_U)), (List.take 32 (List.drop 128 base3_11962_U))]) base3_11962_ok rfl ?_ base3_11962_leafM_ok ?_ base3_11962_rest
  · rw [base3_11962_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11962_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11962_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11962_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11962_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11962_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11963. A private group that is empty is not listed. -/
def base3_11963 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {1, 3}, {2, 5}, {3, 4}, {4, 5}, {1, 4, 5}, {2, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11963_nz : NeZero base3_11963.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11963_U : List (Fin base3_11963.n × Fin base3_11963.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (9 : Fin 15))]

theorem base3_11963_unknowns : base3_11963.unknownList = base3_11963_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11963_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 5), (.pos (.cap 1), 1), (.pos (.cap 4), 2),
    (.pos (.cap 5), 1), (.pos (.floor {0, 1} [0, 1, 2]), 1), (.pos (.floor {0, 2} [0, 1, 3]), 1),
    (.pos (.floor {0, 3} [0, 1, 4, 7]), 2), (.pos (.floor {0, 4} [0, 1, 5, 8]), 1), (.pos (.floor {1, 3} [0, 2, 4, 9]), 2),
    (.pos (.floor {3, 4} [0, 4, 5, 11]), 2), (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 7, 8, 11]), 1), (.pos (.contact 0 2), 2),
    (.pos (.contact 0 3), 4), (.pos (.contact 0 5), 2), (.pos (.nosilent 0 7 1 4), 2),
    (.pos (.nosilent 0 9 2 4), 3), (.pos (.pair 3 4 (none : Option (Fin 15))), 2), (.pos (.pair 3 5 (none : Option (Fin 15))), 1),
    (.pos (.sees 0 5 [6, 10, 12, 13, 14]), 5), (.pos (.sees 1 5 [6, 10, 12, 13, 14]), 1), (.pos (.sees 4 5 [6, 10, 12, 13, 14]), 2),
    (.pos (.sees 5 1 [2, 9, 13]), 1), (.pos (.sees 5 5 [6, 10, 12, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11963_leafM : List (List ℕ) :=
  [[], [], [], [], [7], [11], [147], [291], [533], [2097], [2483], [], [], [], [], [], [], [], [29760], [29760], [29760], [8708], [29760]]

/-- The masks are those of the entries. -/
theorem base3_11963_leafM_ok : base3_11963_leafM = base3_11963_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11963_plainE : base3_11963.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11963_inj : Function.Injective base3_11963.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11963_ok : Leaf.okPart base3_11963 [] base3_11963_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11963_chunk0 : Leaf.unkPartM base3_11963_leaf base3_11963_leafM (List.take 32 base3_11963_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11963_chunk1 : Leaf.unkPartM base3_11963_leaf base3_11963_leafM (List.take 32 (List.drop 32 base3_11963_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11963_chunk2 : Leaf.unkPartM base3_11963_leaf base3_11963_leafM (List.take 32 (List.drop 64 base3_11963_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11963_chunk3 : Leaf.unkPartM base3_11963_leaf base3_11963_leafM (List.take 32 (List.drop 96 base3_11963_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_11963_chunk4 : Leaf.unkPartM base3_11963_leaf base3_11963_leafM (List.take 32 (List.drop 128 base3_11963_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11963_rest : Leaf.restPart base3_11963 base3_11963_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11963_checked : Leaf.check base3_11963 [] base3_11963_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11963) (ok := base3_11963_leaf) (chunks := [(List.take 32 base3_11963_U), (List.take 32 (List.drop 32 base3_11963_U)), (List.take 32 (List.drop 64 base3_11963_U)), (List.take 32 (List.drop 96 base3_11963_U)), (List.take 32 (List.drop 128 base3_11963_U))]) base3_11963_ok rfl ?_ base3_11963_leafM_ok ?_ base3_11963_rest
  · rw [base3_11963_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11963_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11963_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11963_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11963_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11963_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11964. A private group that is empty is not listed. -/
def base3_11964 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {1, 3}, {2, 5}, {3, 5}, {4, 5}, {1, 4, 5}, {2, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11964_nz : NeZero base3_11964.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11964_U : List (Fin base3_11964.n × Fin base3_11964.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (9 : Fin 15))]

theorem base3_11964_unknowns : base3_11964.unknownList = base3_11964_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11964_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 4), 1), (.pos (.floor {0} [0, 1]), 1),
    (.pos (.floor {0, 3} [0, 1, 4, 7]), 1), (.pos (.floor {1, 3} [0, 2, 4, 9]), 1), (.pos (.floor {3, 5} [0, 4, 6, 11]), 1),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 2), (.pos (.contact 0 6), 1),
    (.pos (.nosilent 0 7 1 4), 1), (.pos (.nosilent 0 9 2 4), 1), (.pos (.pair 3 4 (none : Option (Fin 15))), 1),
    (.pos (.sees 0 4 [5, 8, 12, 13, 14]), 2), (.pos (.sees 4 4 [5, 8, 12, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11964_leafM : List (List ℕ) :=
  [[], [], [3], [147], [533], [2129], [], [], [], [], [], [], [28960], [28960]]

/-- The masks are those of the entries. -/
theorem base3_11964_leafM_ok : base3_11964_leafM = base3_11964_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11964_plainE : base3_11964.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11964_inj : Function.Injective base3_11964.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11964_ok : Leaf.okPart base3_11964 [] base3_11964_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11964_chunk0 : Leaf.unkPartM base3_11964_leaf base3_11964_leafM (List.take 32 base3_11964_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11964_chunk1 : Leaf.unkPartM base3_11964_leaf base3_11964_leafM (List.take 32 (List.drop 32 base3_11964_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11964_chunk2 : Leaf.unkPartM base3_11964_leaf base3_11964_leafM (List.take 32 (List.drop 64 base3_11964_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11964_chunk3 : Leaf.unkPartM base3_11964_leaf base3_11964_leafM (List.take 32 (List.drop 96 base3_11964_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_11964_chunk4 : Leaf.unkPartM base3_11964_leaf base3_11964_leafM (List.take 32 (List.drop 128 base3_11964_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11964_rest : Leaf.restPart base3_11964 base3_11964_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11964_checked : Leaf.check base3_11964 [] base3_11964_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11964) (ok := base3_11964_leaf) (chunks := [(List.take 32 base3_11964_U), (List.take 32 (List.drop 32 base3_11964_U)), (List.take 32 (List.drop 64 base3_11964_U)), (List.take 32 (List.drop 96 base3_11964_U)), (List.take 32 (List.drop 128 base3_11964_U))]) base3_11964_ok rfl ?_ base3_11964_leafM_ok ?_ base3_11964_rest
  · rw [base3_11964_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11964_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11964_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11964_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11964_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11964_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11965. A private group that is empty is not listed. -/
def base3_11965 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {1, 4}, {2, 4}, {3, 5}, {1, 4, 5}, {2, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11965_nz : NeZero base3_11965.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11965_U : List (Fin base3_11965.n × Fin base3_11965.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base3_11965_unknowns : base3_11965.unknownList = base3_11965_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11965_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 4), 1), (.pos (.floor {0, 3} [0, 1, 4, 7]), 1),
    (.pos (.floor {3, 5} [0, 4, 6, 11]), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.pair 2 4 (none : Option (Fin 14))), 1), (.pos (.pair 3 4 (none : Option (Fin 14))), 1), (.pos (.sees 0 4 [5, 8, 9, 10, 12, 13]), 1),
    (.pos (.sees 4 4 [5, 8, 9, 10, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11965_leafM : List (List ℕ) :=
  [[], [], [147], [2129], [], [], [], [], [14112], [14112]]

/-- The masks are those of the entries. -/
theorem base3_11965_leafM_ok : base3_11965_leafM = base3_11965_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11965_plainE : base3_11965.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11965_inj : Function.Injective base3_11965.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11965_ok : Leaf.okPart base3_11965 [] base3_11965_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11965_chunk0 : Leaf.unkPartM base3_11965_leaf base3_11965_leafM (List.take 32 base3_11965_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11965_chunk1 : Leaf.unkPartM base3_11965_leaf base3_11965_leafM (List.take 32 (List.drop 32 base3_11965_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11965_chunk2 : Leaf.unkPartM base3_11965_leaf base3_11965_leafM (List.take 32 (List.drop 64 base3_11965_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11965_chunk3 : Leaf.unkPartM base3_11965_leaf base3_11965_leafM (List.take 32 (List.drop 96 base3_11965_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11965_rest : Leaf.restPart base3_11965 base3_11965_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11965_checked : Leaf.check base3_11965 [] base3_11965_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11965) (ok := base3_11965_leaf) (chunks := [(List.take 32 base3_11965_U), (List.take 32 (List.drop 32 base3_11965_U)), (List.take 32 (List.drop 64 base3_11965_U)), (List.take 32 (List.drop 96 base3_11965_U))]) base3_11965_ok rfl ?_ base3_11965_leafM_ok ?_ base3_11965_rest
  · rw [base3_11965_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11965_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11965_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11965_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11965_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11966. A private group that is empty is not listed. -/
def base3_11966 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {1, 4}, {2, 5}, {3, 4}, {3, 5}, {1, 4, 5}, {2, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11966_nz : NeZero base3_11966.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11966_U : List (Fin base3_11966.n × Fin base3_11966.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15))]

theorem base3_11966_unknowns : base3_11966.unknownList = base3_11966_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11966_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 9), (.pos (.cap 1), 2), (.pos (.cap 4), 2),
    (.pos (.cap 5), 2), (.pos (.floor {3} [0, 4]), 2), (.pos (.floor {0, 1} [0, 1, 2]), 2),
    (.pos (.floor {0, 2} [0, 1, 3]), 2), (.pos (.floor {0, 3} [0, 1, 4, 7]), 2), (.pos (.floor {0, 4} [0, 1, 5, 8]), 2),
    (.pos (.floor {1, 4} [0, 2, 5, 9]), 2), (.pos (.floor {3, 4} [0, 4, 5, 11]), 2), (.pos (.floor {3, 5} [0, 4, 6, 12]), 2),
    (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 7, 8, 11]), 2), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 5),
    (.pos (.contact 0 3), 7), (.pos (.contact 0 6), 1), (.pos (.nosilent 0 7 1 4), 4),
    (.pos (.pair 3 5 (none : Option (Fin 15))), 2), (.pos (.sees 0 3 [4, 7, 11, 12]), 1), (.pos (.sees 0 4 [5, 8, 9, 11, 13, 14]), 3),
    (.pos (.sees 0 5 [6, 10, 12, 13, 14]), 6), (.pos (.sees 1 5 [6, 10, 12, 13, 14]), 2), (.pos (.sees 4 1 [2, 9, 13]), 2),
    (.pos (.sees 4 2 [3, 10, 14]), 2), (.pos (.sees 5 5 [6, 10, 12, 13, 14]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11966_leafM : List (List ℕ) :=
  [[], [], [], [], [17], [7], [11], [147], [291], [549], [2097], [4177], [2483], [], [], [], [], [], [], [6288], [27424], [29760], [29760], [8708], [17416], [29760]]

/-- The masks are those of the entries. -/
theorem base3_11966_leafM_ok : base3_11966_leafM = base3_11966_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11966_plainE : base3_11966.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11966_inj : Function.Injective base3_11966.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11966_ok : Leaf.okPart base3_11966 [] base3_11966_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11966_chunk0 : Leaf.unkPartM base3_11966_leaf base3_11966_leafM (List.take 32 base3_11966_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11966_chunk1 : Leaf.unkPartM base3_11966_leaf base3_11966_leafM (List.take 32 (List.drop 32 base3_11966_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11966_chunk2 : Leaf.unkPartM base3_11966_leaf base3_11966_leafM (List.take 32 (List.drop 64 base3_11966_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11966_chunk3 : Leaf.unkPartM base3_11966_leaf base3_11966_leafM (List.take 32 (List.drop 96 base3_11966_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_11966_chunk4 : Leaf.unkPartM base3_11966_leaf base3_11966_leafM (List.take 32 (List.drop 128 base3_11966_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11966_rest : Leaf.restPart base3_11966 base3_11966_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11966_checked : Leaf.check base3_11966 [] base3_11966_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11966) (ok := base3_11966_leaf) (chunks := [(List.take 32 base3_11966_U), (List.take 32 (List.drop 32 base3_11966_U)), (List.take 32 (List.drop 64 base3_11966_U)), (List.take 32 (List.drop 96 base3_11966_U)), (List.take 32 (List.drop 128 base3_11966_U))]) base3_11966_ok rfl ?_ base3_11966_leafM_ok ?_ base3_11966_rest
  · rw [base3_11966_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11966_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11966_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11966_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11966_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11966_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11967. A private group that is empty is not listed. -/
def base3_11967 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {1, 4}, {2, 5}, {3, 5}, {1, 4, 5}, {2, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11967_nz : NeZero base3_11967.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11967_U : List (Fin base3_11967.n × Fin base3_11967.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base3_11967_unknowns : base3_11967.unknownList = base3_11967_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11967_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 6), 1), (.pos (.floor {2, 5} [0, 3, 6, 10]), 1),
    (.pos (.floor {3, 5} [0, 4, 6, 11]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 4), 1), (.pos (.pair 1 6 (none : Option (Fin 14))), 1), (.pos (.pair 2 6 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 4 [5, 8, 9, 12, 13]), 1), (.pos (.sees 6 4 [5, 8, 9, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11967_leafM : List (List ℕ) :=
  [[], [], [1097], [2129], [], [], [], [], [], [13088], [13088]]

/-- The masks are those of the entries. -/
theorem base3_11967_leafM_ok : base3_11967_leafM = base3_11967_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11967_plainE : base3_11967.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11967_inj : Function.Injective base3_11967.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11967_ok : Leaf.okPart base3_11967 [] base3_11967_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11967_chunk0 : Leaf.unkPartM base3_11967_leaf base3_11967_leafM (List.take 32 base3_11967_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11967_chunk1 : Leaf.unkPartM base3_11967_leaf base3_11967_leafM (List.take 32 (List.drop 32 base3_11967_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11967_chunk2 : Leaf.unkPartM base3_11967_leaf base3_11967_leafM (List.take 32 (List.drop 64 base3_11967_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11967_chunk3 : Leaf.unkPartM base3_11967_leaf base3_11967_leafM (List.take 32 (List.drop 96 base3_11967_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11967_rest : Leaf.restPart base3_11967 base3_11967_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11967_checked : Leaf.check base3_11967 [] base3_11967_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11967) (ok := base3_11967_leaf) (chunks := [(List.take 32 base3_11967_U), (List.take 32 (List.drop 32 base3_11967_U)), (List.take 32 (List.drop 64 base3_11967_U)), (List.take 32 (List.drop 96 base3_11967_U))]) base3_11967_ok rfl ?_ base3_11967_leafM_ok ?_ base3_11967_rest
  · rw [base3_11967_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11967_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11967_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11967_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11967_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11968. A private group that is empty is not listed. -/
def base3_11968 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {1, 5}, {2, 5}, {3, 4}, {1, 4, 5}, {2, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11968_nz : NeZero base3_11968.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11968_U : List (Fin base3_11968.n × Fin base3_11968.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base3_11968_unknowns : base3_11968.unknownList = base3_11968_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11968_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 4), 1),
    (.pos (.cap 5), 1), (.pos (.floor {0, 3} [0, 1, 4, 7]), 1), (.pos (.floor {0, 4} [0, 1, 5, 8]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 11]), 1), (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 7, 8, 11]), 1), (.pos (.contact 0 2), 2),
    (.pos (.contact 0 3), 2), (.pos (.pair 1 2 (none : Option (Fin 14))), 1), (.pos (.pair 1 3 (none : Option (Fin 14))), 1),
    (.pos (.pair 2 4 (none : Option (Fin 14))), 1), (.pos (.pair 3 4 (none : Option (Fin 14))), 1), (.pos (.sees 0 5 [6, 9, 10, 12, 13]), 2),
    (.pos (.sees 1 5 [6, 9, 10, 12, 13]), 1), (.pos (.sees 4 5 [6, 9, 10, 12, 13]), 1), (.pos (.sees 5 1 [2, 9, 12]), 1),
    (.pos (.sees 5 2 [3, 10, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11968_leafM : List (List ℕ) :=
  [[], [], [], [], [147], [291], [2097], [2483], [], [], [], [], [], [], [13888], [13888], [13888], [4612], [9224]]

/-- The masks are those of the entries. -/
theorem base3_11968_leafM_ok : base3_11968_leafM = base3_11968_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11968_plainE : base3_11968.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11968_inj : Function.Injective base3_11968.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11968_ok : Leaf.okPart base3_11968 [] base3_11968_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11968_chunk0 : Leaf.unkPartM base3_11968_leaf base3_11968_leafM (List.take 32 base3_11968_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11968_chunk1 : Leaf.unkPartM base3_11968_leaf base3_11968_leafM (List.take 32 (List.drop 32 base3_11968_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11968_chunk2 : Leaf.unkPartM base3_11968_leaf base3_11968_leafM (List.take 32 (List.drop 64 base3_11968_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11968_chunk3 : Leaf.unkPartM base3_11968_leaf base3_11968_leafM (List.take 32 (List.drop 96 base3_11968_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11968_rest : Leaf.restPart base3_11968 base3_11968_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11968_checked : Leaf.check base3_11968 [] base3_11968_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11968) (ok := base3_11968_leaf) (chunks := [(List.take 32 base3_11968_U), (List.take 32 (List.drop 32 base3_11968_U)), (List.take 32 (List.drop 64 base3_11968_U)), (List.take 32 (List.drop 96 base3_11968_U))]) base3_11968_ok rfl ?_ base3_11968_leafM_ok ?_ base3_11968_rest
  · rw [base3_11968_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11968_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11968_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11968_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11968_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11969. A private group that is empty is not listed. -/
def base3_11969 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {1, 5}, {2, 5}, {3, 4}, {3, 5}, {1, 4, 5}, {2, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11969_nz : NeZero base3_11969.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11969_U : List (Fin base3_11969.n × Fin base3_11969.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15))]

theorem base3_11969_unknowns : base3_11969.unknownList = base3_11969_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11969_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 6), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.floor {1, 5} [0, 2, 6, 9]), 1), (.pos (.floor {2, 5} [0, 3, 6, 10]), 1), (.pos (.floor {3, 5} [0, 4, 6, 12]), 1),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 7 1 4), 2), (.pos (.pair 1 6 (none : Option (Fin 15))), 1), (.pos (.sees 0 4 [5, 8, 11, 13, 14]), 2),
    (.pos (.sees 6 4 [5, 8, 11, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11969_leafM : List (List ℕ) :=
  [[], [], [17], [581], [1097], [4177], [], [], [], [], [], [26912], [26912]]

/-- The masks are those of the entries. -/
theorem base3_11969_leafM_ok : base3_11969_leafM = base3_11969_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11969_plainE : base3_11969.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11969_inj : Function.Injective base3_11969.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11969_ok : Leaf.okPart base3_11969 [] base3_11969_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11969_chunk0 : Leaf.unkPartM base3_11969_leaf base3_11969_leafM (List.take 32 base3_11969_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11969_chunk1 : Leaf.unkPartM base3_11969_leaf base3_11969_leafM (List.take 32 (List.drop 32 base3_11969_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11969_chunk2 : Leaf.unkPartM base3_11969_leaf base3_11969_leafM (List.take 32 (List.drop 64 base3_11969_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11969_chunk3 : Leaf.unkPartM base3_11969_leaf base3_11969_leafM (List.take 32 (List.drop 96 base3_11969_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_11969_chunk4 : Leaf.unkPartM base3_11969_leaf base3_11969_leafM (List.take 32 (List.drop 128 base3_11969_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11969_rest : Leaf.restPart base3_11969 base3_11969_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11969_checked : Leaf.check base3_11969 [] base3_11969_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11969) (ok := base3_11969_leaf) (chunks := [(List.take 32 base3_11969_U), (List.take 32 (List.drop 32 base3_11969_U)), (List.take 32 (List.drop 64 base3_11969_U)), (List.take 32 (List.drop 96 base3_11969_U)), (List.take 32 (List.drop 128 base3_11969_U))]) base3_11969_ok rfl ?_ base3_11969_leafM_ok ?_ base3_11969_rest
  · rw [base3_11969_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11969_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11969_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11969_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11969_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11969_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11970. A private group that is empty is not listed. -/
def base3_11970 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 3}, {2, 4}, {2, 5}, {3, 5}, {0, 4, 5}, {1, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 2, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11970_nz : NeZero base3_11970.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11970_U : List (Fin base3_11970.n × Fin base3_11970.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base3_11970_unknowns : base3_11970.unknownList = base3_11970_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11970_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 3), 1), (.pos (.cap 4), 1),
    (.pos (.floor {1, 3} [0, 2, 4, 8]), 1), (.pos (.floor {2, 4} [0, 3, 5, 9]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7]), 1),
    (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 11]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 4), 1), (.pos (.nosilent 0 8 2 4), 1), (.pos (.sees 0 4 [5, 9, 12, 13]), 1),
    (.pos (.sees 0 5 [6, 10, 11, 12, 13]), 1), (.pos (.sees 3 1 [2, 8, 13]), 1), (.pos (.sees 4 4 [5, 9, 12, 13]), 1),
    (.pos (.sees 12 2 [3, 9, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11970_leafM : List (List ℕ) :=
  [[], [], [], [277], [553], [155], [3161], [], [], [], [], [12832], [15424], [8452], [12832], [1544]]

/-- The masks are those of the entries. -/
theorem base3_11970_leafM_ok : base3_11970_leafM = base3_11970_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11970_plainE : base3_11970.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11970_inj : Function.Injective base3_11970.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11970_ok : Leaf.okPart base3_11970 [] base3_11970_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11970_chunk0 : Leaf.unkPartM base3_11970_leaf base3_11970_leafM (List.take 32 base3_11970_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11970_chunk1 : Leaf.unkPartM base3_11970_leaf base3_11970_leafM (List.take 32 (List.drop 32 base3_11970_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11970_chunk2 : Leaf.unkPartM base3_11970_leaf base3_11970_leafM (List.take 32 (List.drop 64 base3_11970_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11970_chunk3 : Leaf.unkPartM base3_11970_leaf base3_11970_leafM (List.take 32 (List.drop 96 base3_11970_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11970_rest : Leaf.restPart base3_11970 base3_11970_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11970_checked : Leaf.check base3_11970 [] base3_11970_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11970) (ok := base3_11970_leaf) (chunks := [(List.take 32 base3_11970_U), (List.take 32 (List.drop 32 base3_11970_U)), (List.take 32 (List.drop 64 base3_11970_U)), (List.take 32 (List.drop 96 base3_11970_U))]) base3_11970_ok rfl ?_ base3_11970_leafM_ok ?_ base3_11970_rest
  · rw [base3_11970_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11970_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11970_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11970_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11970_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11971. A private group that is empty is not listed. -/
def base3_11971 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 3}, {2, 4}, {3, 5}, {0, 4, 5}, {1, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 2, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11971_nz : NeZero base3_11971.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11971_U : List (Fin base3_11971.n × Fin base3_11971.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (7 : Fin 13))]

theorem base3_11971_unknowns : base3_11971.unknownList = base3_11971_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11971_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 4), 1), (.pos (.paircap 3 5), 1),
    (.pos (.floor {0, 3} [0, 1, 4, 7]), 1), (.pos (.floor {1, 3} [0, 2, 4, 8]), 1), (.pos (.floor {2, 4} [0, 3, 5, 9]), 1),
    (.pos (.floor {3, 5} [0, 4, 6, 10]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 4), 1), (.pos (.nosilent 0 8 2 4), 1),
    (.pos (.pair 3 4 (none : Option (Fin 13))), 1), (.pos (.sees 0 4 [5, 9, 11, 12]), 1), (.pos (.sees 0 5 [6, 10, 11, 12]), 1),
    (.pos (.sees 4 4 [5, 9, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11971_leafM : List (List ℕ) :=
  [[], [], [], [147], [277], [553], [1105], [], [], [], [], [], [], [6688], [7232], [6688]]

/-- The masks are those of the entries. -/
theorem base3_11971_leafM_ok : base3_11971_leafM = base3_11971_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11971_plainE : base3_11971.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11971_inj : Function.Injective base3_11971.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11971_ok : Leaf.okPart base3_11971 [] base3_11971_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11971_chunk0 : Leaf.unkPartM base3_11971_leaf base3_11971_leafM (List.take 32 base3_11971_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11971_chunk1 : Leaf.unkPartM base3_11971_leaf base3_11971_leafM (List.take 32 (List.drop 32 base3_11971_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11971_chunk2 : Leaf.unkPartM base3_11971_leaf base3_11971_leafM (List.take 32 (List.drop 64 base3_11971_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11971_chunk3 : Leaf.unkPartM base3_11971_leaf base3_11971_leafM (List.take 32 (List.drop 96 base3_11971_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11971_rest : Leaf.restPart base3_11971 base3_11971_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11971_checked : Leaf.check base3_11971 [] base3_11971_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11971) (ok := base3_11971_leaf) (chunks := [(List.take 32 base3_11971_U), (List.take 32 (List.drop 32 base3_11971_U)), (List.take 32 (List.drop 64 base3_11971_U)), (List.take 32 (List.drop 96 base3_11971_U))]) base3_11971_ok rfl ?_ base3_11971_leafM_ok ?_ base3_11971_rest
  · rw [base3_11971_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11971_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11971_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11971_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11971_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11972. A private group that is empty is not listed. -/
def base3_11972 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 4, 5}, {1, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 2, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11972_nz : NeZero base3_11972.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11972_U : List (Fin base3_11972.n × Fin base3_11972.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base3_11972_unknowns : base3_11972.unknownList = base3_11972_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11972_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 5), 1), (.pos (.floor {2, 4} [0, 3, 5, 9]), 1),
    (.pos (.floor {3, 4} [0, 4, 5]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 4), 1), (.pos (.nosilent 0 8 2 4), 1), (.pos (.sees 0 5 [6, 10, 11, 12, 13]), 1),
    (.pos (.sees 5 0 [1, 7, 12]), 1), (.pos (.sees 5 1 [2, 8, 13]), 1), (.pos (.sees 5 5 [6, 10, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11972_leafM : List (List ℕ) :=
  [[], [], [553], [49], [], [], [], [], [15424], [4226], [8452], [15424]]

/-- The masks are those of the entries. -/
theorem base3_11972_leafM_ok : base3_11972_leafM = base3_11972_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11972_plainE : base3_11972.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11972_inj : Function.Injective base3_11972.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11972_ok : Leaf.okPart base3_11972 [] base3_11972_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11972_chunk0 : Leaf.unkPartM base3_11972_leaf base3_11972_leafM (List.take 32 base3_11972_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11972_chunk1 : Leaf.unkPartM base3_11972_leaf base3_11972_leafM (List.take 32 (List.drop 32 base3_11972_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11972_chunk2 : Leaf.unkPartM base3_11972_leaf base3_11972_leafM (List.take 32 (List.drop 64 base3_11972_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11972_chunk3 : Leaf.unkPartM base3_11972_leaf base3_11972_leafM (List.take 32 (List.drop 96 base3_11972_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11972_rest : Leaf.restPart base3_11972 base3_11972_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11972_checked : Leaf.check base3_11972 [] base3_11972_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11972) (ok := base3_11972_leaf) (chunks := [(List.take 32 base3_11972_U), (List.take 32 (List.drop 32 base3_11972_U)), (List.take 32 (List.drop 64 base3_11972_U)), (List.take 32 (List.drop 96 base3_11972_U))]) base3_11972_ok rfl ?_ base3_11972_leafM_ok ?_ base3_11972_rest
  · rw [base3_11972_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11972_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11972_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11972_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11972_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11973. A private group that is empty is not listed. -/
def base3_11973 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 3}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {0, 4, 5}, {1, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11973_nz : NeZero base3_11973.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11973_U : List (Fin base3_11973.n × Fin base3_11973.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (8 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (1 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15))]

theorem base3_11973_unknowns : base3_11973.unknownList = base3_11973_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11973_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 3), 1), (.pos (.cap 4), 2),
    (.pos (.floor {0, 2} [0, 1, 3]), 1), (.pos (.floor {0, 3} [0, 1, 4, 7]), 2), (.pos (.floor {1, 2} [0, 2, 3]), 1),
    (.pos (.floor {1, 3} [0, 2, 4, 8]), 2), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 9, 11]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 12]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.contact 0 5), 2), (.pos (.nosilent 0 7 1 4), 2), (.pos (.nosilent 0 8 2 4), 2),
    (.pos (.pair 3 4 (none : Option (Fin 15))), 1), (.pos (.sees 0 4 [5, 9, 11, 13, 14]), 1), (.pos (.sees 0 5 [6, 10, 12, 13, 14]), 3),
    (.pos (.sees 4 4 [5, 9, 11, 13, 14]), 1), (.pos (.sees 4 5 [6, 10, 12, 13, 14]), 1), (.pos (.sees 13 2 [3, 9, 10]), 1),
    (.pos (.sees 14 2 [3, 9, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11973_leafM : List (List ℕ) :=
  [[], [], [], [11], [147], [13], [277], [2617], [5209], [], [], [], [], [], [], [], [27168], [29760], [27168], [29760], [1544], [1544]]

/-- The masks are those of the entries. -/
theorem base3_11973_leafM_ok : base3_11973_leafM = base3_11973_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11973_plainE : base3_11973.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11973_inj : Function.Injective base3_11973.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11973_ok : Leaf.okPart base3_11973 [] base3_11973_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11973_chunk0 : Leaf.unkPartM base3_11973_leaf base3_11973_leafM (List.take 32 base3_11973_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11973_chunk1 : Leaf.unkPartM base3_11973_leaf base3_11973_leafM (List.take 32 (List.drop 32 base3_11973_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11973_chunk2 : Leaf.unkPartM base3_11973_leaf base3_11973_leafM (List.take 32 (List.drop 64 base3_11973_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11973_chunk3 : Leaf.unkPartM base3_11973_leaf base3_11973_leafM (List.take 32 (List.drop 96 base3_11973_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_11973_chunk4 : Leaf.unkPartM base3_11973_leaf base3_11973_leafM (List.take 32 (List.drop 128 base3_11973_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11973_rest : Leaf.restPart base3_11973 base3_11973_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11973_checked : Leaf.check base3_11973 [] base3_11973_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11973) (ok := base3_11973_leaf) (chunks := [(List.take 32 base3_11973_U), (List.take 32 (List.drop 32 base3_11973_U)), (List.take 32 (List.drop 64 base3_11973_U)), (List.take 32 (List.drop 96 base3_11973_U)), (List.take 32 (List.drop 128 base3_11973_U))]) base3_11973_ok rfl ?_ base3_11973_leafM_ok ?_ base3_11973_rest
  · rw [base3_11973_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11973_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11973_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11973_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11973_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11973_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11974. A private group that is empty is not listed. -/
def base3_11974 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 3}, {2, 4}, {2, 5}, {3, 4}, {4, 5}, {0, 4, 5}, {1, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11974_nz : NeZero base3_11974.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11974_U : List (Fin base3_11974.n × Fin base3_11974.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (8 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (1 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15))]

theorem base3_11974_unknowns : base3_11974.unknownList = base3_11974_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11974_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 8), (.pos (.cap 3), 1), (.pos (.cap 4), 4),
    (.pos (.floor {0, 2} [0, 1, 3]), 1), (.pos (.floor {0, 3} [0, 1, 4, 7]), 4), (.pos (.floor {1, 2} [0, 2, 3]), 1),
    (.pos (.floor {1, 3} [0, 2, 4, 8]), 4), (.pos (.floor {2, 4} [0, 3, 5, 9]), 1), (.pos (.floor {2, 5} [0, 3, 6, 10]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 11]), 4), (.pos (.contact 0 1), 3), (.pos (.contact 0 2), 3),
    (.pos (.contact 0 3), 5), (.pos (.contact 0 6), 2), (.pos (.nosilent 0 7 1 4), 4),
    (.pos (.nosilent 0 8 2 4), 4), (.pos (.pair 3 4 (none : Option (Fin 15))), 4), (.pos (.sees 0 4 [5, 9, 11, 12, 13, 14]), 3),
    (.pos (.sees 0 5 [6, 10, 12, 13, 14]), 5), (.pos (.sees 3 3 [4, 7, 8, 11]), 1), (.pos (.sees 4 5 [6, 10, 12, 13, 14]), 4),
    (.pos (.sees 12 2 [3, 9, 10]), 1), (.pos (.sees 13 2 [3, 9, 10]), 1), (.pos (.sees 14 2 [3, 9, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11974_leafM : List (List ℕ) :=
  [[], [], [], [11], [147], [13], [277], [553], [1097], [2097], [], [], [], [], [], [], [], [31264], [29760], [2448], [29760], [1544], [1544], [1544]]

/-- The masks are those of the entries. -/
theorem base3_11974_leafM_ok : base3_11974_leafM = base3_11974_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11974_plainE : base3_11974.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11974_inj : Function.Injective base3_11974.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11974_ok : Leaf.okPart base3_11974 [] base3_11974_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11974_chunk0 : Leaf.unkPartM base3_11974_leaf base3_11974_leafM (List.take 32 base3_11974_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11974_chunk1 : Leaf.unkPartM base3_11974_leaf base3_11974_leafM (List.take 32 (List.drop 32 base3_11974_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11974_chunk2 : Leaf.unkPartM base3_11974_leaf base3_11974_leafM (List.take 32 (List.drop 64 base3_11974_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11974_chunk3 : Leaf.unkPartM base3_11974_leaf base3_11974_leafM (List.take 32 (List.drop 96 base3_11974_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_11974_chunk4 : Leaf.unkPartM base3_11974_leaf base3_11974_leafM (List.take 32 (List.drop 128 base3_11974_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11974_rest : Leaf.restPart base3_11974 base3_11974_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11974_checked : Leaf.check base3_11974 [] base3_11974_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11974) (ok := base3_11974_leaf) (chunks := [(List.take 32 base3_11974_U), (List.take 32 (List.drop 32 base3_11974_U)), (List.take 32 (List.drop 64 base3_11974_U)), (List.take 32 (List.drop 96 base3_11974_U)), (List.take 32 (List.drop 128 base3_11974_U))]) base3_11974_ok rfl ?_ base3_11974_leafM_ok ?_ base3_11974_rest
  · rw [base3_11974_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11974_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11974_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11974_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11974_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11974_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11975. A private group that is empty is not listed. -/
def base3_11975 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 4}, {2, 4}, {3, 5}, {0, 4, 5}, {2, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 2, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11975_nz : NeZero base3_11975.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11975_U : List (Fin base3_11975.n × Fin base3_11975.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (7 : Fin 13))]

theorem base3_11975_unknowns : base3_11975.unknownList = base3_11975_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11975_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 4), 1), (.pos (.cap 5), 1),
    (.pos (.floor {0, 3} [0, 1, 4, 7]), 1), (.pos (.floor {1, 4} [0, 2, 5, 8]), 1), (.pos (.floor {3, 5} [0, 4, 6, 10]), 1),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 9]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 4), 1), (.pos (.pair 4 5 (none : Option (Fin 13))), 1),
    (.pos (.sees 0 4 [5, 8, 9, 11, 12]), 1), (.pos (.sees 0 5 [6, 10, 11, 12]), 1), (.pos (.sees 4 1 [2, 8]), 1),
    (.pos (.sees 5 0 [1, 7, 11]), 1), (.pos (.sees 5 5 [6, 10, 11, 12]), 1), (.pos (.sees 11 3 [4, 7, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11975_leafM : List (List ℕ) :=
  [[], [], [], [147], [293], [1105], [569], [], [], [], [], [], [6944], [7232], [260], [2178], [7232], [1168]]

/-- The masks are those of the entries. -/
theorem base3_11975_leafM_ok : base3_11975_leafM = base3_11975_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11975_plainE : base3_11975.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11975_inj : Function.Injective base3_11975.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11975_ok : Leaf.okPart base3_11975 [] base3_11975_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11975_chunk0 : Leaf.unkPartM base3_11975_leaf base3_11975_leafM (List.take 32 base3_11975_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11975_chunk1 : Leaf.unkPartM base3_11975_leaf base3_11975_leafM (List.take 32 (List.drop 32 base3_11975_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11975_chunk2 : Leaf.unkPartM base3_11975_leaf base3_11975_leafM (List.take 32 (List.drop 64 base3_11975_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11975_chunk3 : Leaf.unkPartM base3_11975_leaf base3_11975_leafM (List.take 32 (List.drop 96 base3_11975_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11975_rest : Leaf.restPart base3_11975 base3_11975_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11975_checked : Leaf.check base3_11975 [] base3_11975_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11975) (ok := base3_11975_leaf) (chunks := [(List.take 32 base3_11975_U), (List.take 32 (List.drop 32 base3_11975_U)), (List.take 32 (List.drop 64 base3_11975_U)), (List.take 32 (List.drop 96 base3_11975_U))]) base3_11975_ok rfl ?_ base3_11975_leafM_ok ?_ base3_11975_rest
  · rw [base3_11975_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11975_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11975_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11975_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11975_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11976. A private group that is empty is not listed. -/
def base3_11976 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 4}, {2, 5}, {3, 4}, {3, 5}, {0, 4, 5}, {2, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 2, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11976_nz : NeZero base3_11976.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11976_U : List (Fin base3_11976.n × Fin base3_11976.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base3_11976_unknowns : base3_11976.unknownList = base3_11976_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11976_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 5), 1), (.pos (.floor {1, 4} [0, 2, 5, 8]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 10]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 7 1 4), 1), (.pos (.pair 3 5 (none : Option (Fin 14))), 1), (.pos (.sees 0 5 [6, 9, 11, 12, 13]), 1),
    (.pos (.sees 5 0 [1, 7, 12]), 1), (.pos (.sees 5 5 [6, 9, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11976_leafM : List (List ℕ) :=
  [[], [], [293], [1073], [], [], [], [], [14912], [4226], [14912]]

/-- The masks are those of the entries. -/
theorem base3_11976_leafM_ok : base3_11976_leafM = base3_11976_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11976_plainE : base3_11976.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11976_inj : Function.Injective base3_11976.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11976_ok : Leaf.okPart base3_11976 [] base3_11976_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11976_chunk0 : Leaf.unkPartM base3_11976_leaf base3_11976_leafM (List.take 32 base3_11976_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11976_chunk1 : Leaf.unkPartM base3_11976_leaf base3_11976_leafM (List.take 32 (List.drop 32 base3_11976_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11976_chunk2 : Leaf.unkPartM base3_11976_leaf base3_11976_leafM (List.take 32 (List.drop 64 base3_11976_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11976_chunk3 : Leaf.unkPartM base3_11976_leaf base3_11976_leafM (List.take 32 (List.drop 96 base3_11976_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11976_rest : Leaf.restPart base3_11976 base3_11976_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11976_checked : Leaf.check base3_11976 [] base3_11976_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11976) (ok := base3_11976_leaf) (chunks := [(List.take 32 base3_11976_U), (List.take 32 (List.drop 32 base3_11976_U)), (List.take 32 (List.drop 64 base3_11976_U)), (List.take 32 (List.drop 96 base3_11976_U))]) base3_11976_ok rfl ?_ base3_11976_leafM_ok ?_ base3_11976_rest
  · rw [base3_11976_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11976_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11976_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11976_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11976_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11977. A private group that is empty is not listed. -/
def base3_11977 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 4}, {2, 5}, {3, 5}, {0, 4, 5}, {2, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 2, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11977_nz : NeZero base3_11977.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11977_U : List (Fin base3_11977.n × Fin base3_11977.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (7 : Fin 13))]

theorem base3_11977_unknowns : base3_11977.unknownList = base3_11977_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11977_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 6), 1), (.pos (.floor {2, 5} [0, 3, 6, 9]), 1),
    (.pos (.floor {3, 5} [0, 4, 6, 10]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 4), 1), (.pos (.pair 2 6 (none : Option (Fin 13))), 1), (.pos (.sees 0 4 [5, 8, 11, 12]), 1),
    (.pos (.sees 6 0 [1, 7, 11]), 1), (.pos (.sees 6 4 [5, 8, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11977_leafM : List (List ℕ) :=
  [[], [], [585], [1105], [], [], [], [], [6432], [2178], [6432]]

/-- The masks are those of the entries. -/
theorem base3_11977_leafM_ok : base3_11977_leafM = base3_11977_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11977_plainE : base3_11977.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11977_inj : Function.Injective base3_11977.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11977_ok : Leaf.okPart base3_11977 [] base3_11977_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11977_chunk0 : Leaf.unkPartM base3_11977_leaf base3_11977_leafM (List.take 32 base3_11977_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11977_chunk1 : Leaf.unkPartM base3_11977_leaf base3_11977_leafM (List.take 32 (List.drop 32 base3_11977_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11977_chunk2 : Leaf.unkPartM base3_11977_leaf base3_11977_leafM (List.take 32 (List.drop 64 base3_11977_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11977_chunk3 : Leaf.unkPartM base3_11977_leaf base3_11977_leafM (List.take 32 (List.drop 96 base3_11977_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11977_rest : Leaf.restPart base3_11977 base3_11977_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11977_checked : Leaf.check base3_11977 [] base3_11977_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11977) (ok := base3_11977_leaf) (chunks := [(List.take 32 base3_11977_U), (List.take 32 (List.drop 32 base3_11977_U)), (List.take 32 (List.drop 64 base3_11977_U)), (List.take 32 (List.drop 96 base3_11977_U))]) base3_11977_ok rfl ?_ base3_11977_leafM_ok ?_ base3_11977_rest
  · rw [base3_11977_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11977_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11977_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11977_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11977_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11978. A private group that is empty is not listed. -/
def base3_11978 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 4}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {0, 4, 5}, {1, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11978_nz : NeZero base3_11978.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11978_U : List (Fin base3_11978.n × Fin base3_11978.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (8 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (8 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (1 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (7 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15))]

theorem base3_11978_unknowns : base3_11978.unknownList = base3_11978_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11978_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 5), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.floor {1, 4} [0, 2, 5, 8]), 1), (.pos (.floor {2, 4} [0, 3, 5, 9]), 1), (.pos (.floor {3, 4} [0, 4, 5, 11]), 1),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 7 1 4), 2), (.pos (.sees 0 5 [6, 10, 12, 13, 14]), 2), (.pos (.sees 5 0 [1, 7, 13]), 1),
    (.pos (.sees 5 5 [6, 10, 12, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11978_leafM : List (List ℕ) :=
  [[], [], [17], [293], [553], [2097], [], [], [], [], [29760], [8322], [29760]]

/-- The masks are those of the entries. -/
theorem base3_11978_leafM_ok : base3_11978_leafM = base3_11978_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11978_plainE : base3_11978.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11978_inj : Function.Injective base3_11978.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11978_ok : Leaf.okPart base3_11978 [] base3_11978_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11978_chunk0 : Leaf.unkPartM base3_11978_leaf base3_11978_leafM (List.take 32 base3_11978_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11978_chunk1 : Leaf.unkPartM base3_11978_leaf base3_11978_leafM (List.take 32 (List.drop 32 base3_11978_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11978_chunk2 : Leaf.unkPartM base3_11978_leaf base3_11978_leafM (List.take 32 (List.drop 64 base3_11978_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11978_chunk3 : Leaf.unkPartM base3_11978_leaf base3_11978_leafM (List.take 32 (List.drop 96 base3_11978_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_11978_chunk4 : Leaf.unkPartM base3_11978_leaf base3_11978_leafM (List.take 32 (List.drop 128 base3_11978_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11978_rest : Leaf.restPart base3_11978 base3_11978_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11978_checked : Leaf.check base3_11978 [] base3_11978_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11978) (ok := base3_11978_leaf) (chunks := [(List.take 32 base3_11978_U), (List.take 32 (List.drop 32 base3_11978_U)), (List.take 32 (List.drop 64 base3_11978_U)), (List.take 32 (List.drop 96 base3_11978_U)), (List.take 32 (List.drop 128 base3_11978_U))]) base3_11978_ok rfl ?_ base3_11978_leafM_ok ?_ base3_11978_rest
  · rw [base3_11978_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11978_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11978_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11978_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11978_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11978_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11979. A private group that is empty is not listed. -/
def base3_11979 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 4}, {2, 4}, {2, 5}, {3, 5}, {0, 4, 5}, {1, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11979_nz : NeZero base3_11979.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11979_U : List (Fin base3_11979.n × Fin base3_11979.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base3_11979_unknowns : base3_11979.unknownList = base3_11979_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11979_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 6), 1), (.pos (.floor {2, 5} [0, 3, 6, 10]), 1),
    (.pos (.floor {3, 5} [0, 4, 6, 11]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 4), 1), (.pos (.pair 2 6 (none : Option (Fin 14))), 1), (.pos (.sees 0 4 [5, 8, 9, 12, 13]), 1),
    (.pos (.sees 6 0 [1, 7, 12]), 1), (.pos (.sees 6 4 [5, 8, 9, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11979_leafM : List (List ℕ) :=
  [[], [], [1097], [2129], [], [], [], [], [13088], [4226], [13088]]

/-- The masks are those of the entries. -/
theorem base3_11979_leafM_ok : base3_11979_leafM = base3_11979_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11979_plainE : base3_11979.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11979_inj : Function.Injective base3_11979.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11979_ok : Leaf.okPart base3_11979 [] base3_11979_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11979_chunk0 : Leaf.unkPartM base3_11979_leaf base3_11979_leafM (List.take 32 base3_11979_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11979_chunk1 : Leaf.unkPartM base3_11979_leaf base3_11979_leafM (List.take 32 (List.drop 32 base3_11979_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11979_chunk2 : Leaf.unkPartM base3_11979_leaf base3_11979_leafM (List.take 32 (List.drop 64 base3_11979_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11979_chunk3 : Leaf.unkPartM base3_11979_leaf base3_11979_leafM (List.take 32 (List.drop 96 base3_11979_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11979_rest : Leaf.restPart base3_11979 base3_11979_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11979_checked : Leaf.check base3_11979 [] base3_11979_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11979) (ok := base3_11979_leaf) (chunks := [(List.take 32 base3_11979_U), (List.take 32 (List.drop 32 base3_11979_U)), (List.take 32 (List.drop 64 base3_11979_U)), (List.take 32 (List.drop 96 base3_11979_U))]) base3_11979_ok rfl ?_ base3_11979_leafM_ok ?_ base3_11979_rest
  · rw [base3_11979_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11979_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11979_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11979_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11979_chunk3

end Erdos151
