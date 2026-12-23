import MathProofs.Erdos151.RamseyClassFast

/-! Representatives 11180 to 11199 of the count triple (7, 19, 37) at 131 edges.
Every representative is a configuration with one leaf whose certificate the kernel
checks in parts: the entries, the unknowns in chunks (by the values of their positions and
the bit masks of their lists), and the remaining conditions. The unknowns are listed once;
the chunks are cuts of that list. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11180. A private group that is empty is not listed. -/
def base3_11180 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {3, 5}, {4, 5}, {2, 3, 4}, {2, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11180_nz : NeZero base3_11180.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11180_U : List (Fin base3_11180.n × Fin base3_11180.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((1 : Fin 12), (11 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (8 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((2 : Fin 12), (11 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (8 : Fin 12)), ((3 : Fin 12), (9 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (9 : Fin 12)), ((4 : Fin 12), (11 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (10 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (10 : Fin 12)), ((7 : Fin 12), (11 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (2 : Fin 12)), ((8 : Fin 12), (3 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (7 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (3 : Fin 12)), ((9 : Fin 12), (4 : Fin 12)), ((9 : Fin 12), (7 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (6 : Fin 12)), ((10 : Fin 12), (7 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (1 : Fin 12)), ((11 : Fin 12), (2 : Fin 12)), ((11 : Fin 12), (4 : Fin 12)), ((11 : Fin 12), (7 : Fin 12))]

theorem base3_11180_unknowns : base3_11180.unknownList = base3_11180_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11180_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 2), 2), (.pos (.cap 4), 2),
    (.pos (.paircap 4 6), 2), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 4), (.pos (.floor {1, 2} [0, 2, 3]), 2),
    (.pos (.floor {3, 5} [0, 4, 6, 8]), 4), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 4), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 2),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 2), (.pos (.contact 0 3), 2),
    (.pos (.nosilent 0 7 1 2), 2), (.pos (.pair 2 4 (none : Option (Fin 12))), 1), (.pos (.pair 2 5 (none : Option (Fin 12))), 1),
    (.pos (.pair 2 6 (none : Option (Fin 12))), 1), (.pos (.pair 4 5 (none : Option (Fin 12))), 2), (.pos (.sees 0 4 [5, 9, 10, 11]), 4),
    (.pos (.sees 2 3 [4, 8, 10]), 1), (.pos (.sees 2 4 [5, 9, 10, 11]), 1), (.pos (.sees 2 5 [6, 8, 9, 11]), 1),
    (.pos (.sees 4 2 [3, 10, 11]), 2), (.pos (.sees 9 3 [4, 8, 10]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11180_leafM : List (List ℕ) :=
  [[], [], [], [], [], [13], [337], [], [151], [], [], [], [], [], [], [], [], [3616], [1296], [3616], [2880], [3080], [1296]]

/-- The masks are those of the entries. -/
theorem base3_11180_leafM_ok : base3_11180_leafM = base3_11180_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11180_plainE : base3_11180.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11180_inj : Function.Injective base3_11180.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11180_ok : Leaf.okPart base3_11180 [] base3_11180_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11180_chunk0 : Leaf.unkPartM base3_11180_leaf base3_11180_leafM (List.take 32 base3_11180_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11180_chunk1 : Leaf.unkPartM base3_11180_leaf base3_11180_leafM (List.take 32 (List.drop 32 base3_11180_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11180_chunk2 : Leaf.unkPartM base3_11180_leaf base3_11180_leafM (List.take 32 (List.drop 64 base3_11180_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11180_chunk3 : Leaf.unkPartM base3_11180_leaf base3_11180_leafM (List.take 32 (List.drop 96 base3_11180_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11180_rest : Leaf.restPart base3_11180 base3_11180_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11180_checked : Leaf.check base3_11180 [] base3_11180_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11180) (ok := base3_11180_leaf) (chunks := [(List.take 32 base3_11180_U), (List.take 32 (List.drop 32 base3_11180_U)), (List.take 32 (List.drop 64 base3_11180_U)), (List.take 32 (List.drop 96 base3_11180_U))]) base3_11180_ok rfl ?_ base3_11180_leafM_ok ?_ base3_11180_rest
  · rw [base3_11180_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11180_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11180_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11180_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11180_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11181. A private group that is empty is not listed. -/
def base3_11181 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {3, 5}, {4, 5}, {2, 3, 4}, {2, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11181_nz : NeZero base3_11181.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11181_U : List (Fin base3_11181.n × Fin base3_11181.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base3_11181_unknowns : base3_11181.unknownList = base3_11181_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11181_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 1), 1), (.pos (.cap 4), 2),
    (.pos (.floor {1} [0, 2]), 2), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 4), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 8]), 4),
    (.pos (.floor {1, 3} [0, 2, 4, 9]), 1), (.pos (.floor {2, 3} [0, 3, 4]), 1), (.pos (.floor {3, 5} [0, 4, 6, 10]), 1),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 4), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 9]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 8]), 1),
    (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 10]), 1), (.pos (.contact 0 1), 2), (.pos (.contact 0 3), 2),
    (.pos (.contact 0 5), 2), (.pos (.nosilent 0 7 1 2), 3), (.pos (.nosilent 0 8 1 3), 3),
    (.pos (.nosilent 0 9 2 4), 2), (.pos (.sees 0 4 [5, 11, 12, 13]), 2), (.pos (.sees 0 5 [6, 10, 11, 13]), 2),
    (.pos (.sees 1 4 [5, 11, 12, 13]), 1), (.pos (.sees 4 4 [5, 11, 12, 13]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11181_leafM : List (List ℕ) :=
  [[], [], [], [5], [], [], [533], [25], [1105], [], [663], [283], [1107], [], [], [], [], [], [], [14368], [11328], [14368], [14368]]

/-- The masks are those of the entries. -/
theorem base3_11181_leafM_ok : base3_11181_leafM = base3_11181_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11181_plainE : base3_11181.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11181_inj : Function.Injective base3_11181.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11181_ok : Leaf.okPart base3_11181 [] base3_11181_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11181_chunk0 : Leaf.unkPartM base3_11181_leaf base3_11181_leafM (List.take 32 base3_11181_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11181_chunk1 : Leaf.unkPartM base3_11181_leaf base3_11181_leafM (List.take 32 (List.drop 32 base3_11181_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11181_chunk2 : Leaf.unkPartM base3_11181_leaf base3_11181_leafM (List.take 32 (List.drop 64 base3_11181_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11181_chunk3 : Leaf.unkPartM base3_11181_leaf base3_11181_leafM (List.take 32 (List.drop 96 base3_11181_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11181_rest : Leaf.restPart base3_11181 base3_11181_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11181_checked : Leaf.check base3_11181 [] base3_11181_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11181) (ok := base3_11181_leaf) (chunks := [(List.take 32 base3_11181_U), (List.take 32 (List.drop 32 base3_11181_U)), (List.take 32 (List.drop 64 base3_11181_U)), (List.take 32 (List.drop 96 base3_11181_U))]) base3_11181_ok rfl ?_ base3_11181_leafM_ok ?_ base3_11181_rest
  · rw [base3_11181_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11181_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11181_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11181_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11181_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11182. A private group that is empty is not listed. -/
def base3_11182 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {2, 4}, {3, 5}, {4, 5}, {1, 3, 4}, {1, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 2, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11182_nz : NeZero base3_11182.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11182_U : List (Fin base3_11182.n × Fin base3_11182.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base3_11182_unknowns : base3_11182.unknownList = base3_11182_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11182_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 4 6), 1), (.pos (.floor {1} [0, 2]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 8]), 1), (.pos (.floor {3, 5} [0, 4, 6, 10]), 1),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 1 3), 1), (.pos (.sees 0 4 [5, 9, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11182_leafM : List (List ℕ) :=
  [[], [], [5], [], [], [1105], [], [], [], [], [], [14880]]

/-- The masks are those of the entries. -/
theorem base3_11182_leafM_ok : base3_11182_leafM = base3_11182_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11182_plainE : base3_11182.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11182_inj : Function.Injective base3_11182.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11182_ok : Leaf.okPart base3_11182 [] base3_11182_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11182_chunk0 : Leaf.unkPartM base3_11182_leaf base3_11182_leafM (List.take 32 base3_11182_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11182_chunk1 : Leaf.unkPartM base3_11182_leaf base3_11182_leafM (List.take 32 (List.drop 32 base3_11182_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11182_chunk2 : Leaf.unkPartM base3_11182_leaf base3_11182_leafM (List.take 32 (List.drop 64 base3_11182_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11182_chunk3 : Leaf.unkPartM base3_11182_leaf base3_11182_leafM (List.take 32 (List.drop 96 base3_11182_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11182_rest : Leaf.restPart base3_11182 base3_11182_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11182_checked : Leaf.check base3_11182 [] base3_11182_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11182) (ok := base3_11182_leaf) (chunks := [(List.take 32 base3_11182_U), (List.take 32 (List.drop 32 base3_11182_U)), (List.take 32 (List.drop 64 base3_11182_U)), (List.take 32 (List.drop 96 base3_11182_U))]) base3_11182_ok rfl ?_ base3_11182_leafM_ok ?_ base3_11182_rest
  · rw [base3_11182_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11182_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11182_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11182_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11182_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11183. A private group that is empty is not listed. -/
def base3_11183 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {1, 3, 4}, {1, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11183_nz : NeZero base3_11183.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11183_U : List (Fin base3_11183.n × Fin base3_11183.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (6 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (8 : Fin 15))]

theorem base3_11183_unknowns : base3_11183.unknownList = base3_11183_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11183_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.floor {1} [0, 2]), 2), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.floor {5} [0, 6]), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 8]), 2),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 2), (.pos (.contact 0 1), 2), (.pos (.contact 0 3), 2),
    (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 2), (.pos (.nosilent 0 8 1 3), 2),
    (.pos (.sees 0 3 [4, 10, 11, 13]), 1), (.pos (.sees 0 4 [5, 10, 12, 13, 14]), 1), (.pos (.sees 0 5 [6, 9, 11, 12, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11183_leafM : List (List ℕ) :=
  [[], [5], [17], [65], [], [], [], [], [], [], [], [], [11280], [29728], [23104]]

/-- The masks are those of the entries. -/
theorem base3_11183_leafM_ok : base3_11183_leafM = base3_11183_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11183_plainE : base3_11183.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11183_inj : Function.Injective base3_11183.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11183_ok : Leaf.okPart base3_11183 [] base3_11183_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11183_chunk0 : Leaf.unkPartM base3_11183_leaf base3_11183_leafM (List.take 32 base3_11183_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11183_chunk1 : Leaf.unkPartM base3_11183_leaf base3_11183_leafM (List.take 32 (List.drop 32 base3_11183_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11183_chunk2 : Leaf.unkPartM base3_11183_leaf base3_11183_leafM (List.take 32 (List.drop 64 base3_11183_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11183_chunk3 : Leaf.unkPartM base3_11183_leaf base3_11183_leafM (List.take 32 (List.drop 96 base3_11183_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_11183_chunk4 : Leaf.unkPartM base3_11183_leaf base3_11183_leafM (List.take 32 (List.drop 128 base3_11183_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11183_rest : Leaf.restPart base3_11183 base3_11183_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11183_checked : Leaf.check base3_11183 [] base3_11183_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11183) (ok := base3_11183_leaf) (chunks := [(List.take 32 base3_11183_U), (List.take 32 (List.drop 32 base3_11183_U)), (List.take 32 (List.drop 64 base3_11183_U)), (List.take 32 (List.drop 96 base3_11183_U)), (List.take 32 (List.drop 128 base3_11183_U))]) base3_11183_ok rfl ?_ base3_11183_leafM_ok ?_ base3_11183_rest
  · rw [base3_11183_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11183_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11183_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11183_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11183_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11183_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11184. A private group that is empty is not listed. -/
def base3_11184 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {1, 4}, {4, 5}, {2, 3, 5}, {2, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 2, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11184_nz : NeZero base3_11184.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11184_U : List (Fin base3_11184.n × Fin base3_11184.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (8 : Fin 13))]

theorem base3_11184_unknowns : base3_11184.unknownList = base3_11184_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11184_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {1} [0, 2]), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {0, 3} [0, 1, 4, 8]), 1), (.pos (.impossibleFloor {0, 1, 3} [0, 1, 2, 4, 7, 8]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 3), 1), (.pos (.contact 0 5), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 1 4), 1), (.pos (.sees 0 5 [6, 10, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11184_leafM : List (List ℕ) :=
  [[], [5], [17], [], [], [], [], [], [], [], [], [7232]]

/-- The masks are those of the entries. -/
theorem base3_11184_leafM_ok : base3_11184_leafM = base3_11184_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11184_plainE : base3_11184.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11184_inj : Function.Injective base3_11184.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11184_ok : Leaf.okPart base3_11184 [] base3_11184_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11184_chunk0 : Leaf.unkPartM base3_11184_leaf base3_11184_leafM (List.take 32 base3_11184_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11184_chunk1 : Leaf.unkPartM base3_11184_leaf base3_11184_leafM (List.take 32 (List.drop 32 base3_11184_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11184_chunk2 : Leaf.unkPartM base3_11184_leaf base3_11184_leafM (List.take 32 (List.drop 64 base3_11184_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11184_chunk3 : Leaf.unkPartM base3_11184_leaf base3_11184_leafM (List.take 32 (List.drop 96 base3_11184_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11184_rest : Leaf.restPart base3_11184 base3_11184_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11184_checked : Leaf.check base3_11184 [] base3_11184_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11184) (ok := base3_11184_leaf) (chunks := [(List.take 32 base3_11184_U), (List.take 32 (List.drop 32 base3_11184_U)), (List.take 32 (List.drop 64 base3_11184_U)), (List.take 32 (List.drop 96 base3_11184_U))]) base3_11184_ok rfl ?_ base3_11184_leafM_ok ?_ base3_11184_rest
  · rw [base3_11184_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11184_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11184_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11184_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11184_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11185. A private group that is empty is not listed. -/
def base3_11185 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {0, 4}, {1, 3}, {4, 5}, {2, 3, 5}, {2, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11185_nz : NeZero base3_11185.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11185_U : List (Fin base3_11185.n × Fin base3_11185.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (10 : Fin 14))]

theorem base3_11185_unknowns : base3_11185.unknownList = base3_11185_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11185_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {0, 2} [0, 1, 3]), 1), (.pos (.floor {0, 3} [0, 1, 4, 8]), 1),
    (.pos (.floor {0, 4} [0, 1, 5, 9]), 1), (.pos (.impossibleFloor {0, 1, 3} [0, 1, 2, 4, 7, 8, 10]), 2), (.pos (.contact 0 2), 2),
    (.pos (.contact 0 3), 1), (.pos (.contact 0 6), 1), (.pos (.nosilent 0 7 1 2), 2),
    (.pos (.nosilent 0 8 1 4), 1), (.pos (.nosilent 0 10 2 4), 2), (.pos (.sees 0 4 [5, 9, 11, 13]), 1),
    (.pos (.sees 0 5 [6, 11, 12, 13]), 1), (.pos (.sees 1 1 [2, 7, 10]), 1), (.pos (.sees 1 5 [6, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11185_leafM : List (List ℕ) :=
  [[], [], [17], [], [11], [275], [547], [], [], [], [], [], [], [], [10784], [14400], [1156], [14400]]

/-- The masks are those of the entries. -/
theorem base3_11185_leafM_ok : base3_11185_leafM = base3_11185_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11185_plainE : base3_11185.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11185_inj : Function.Injective base3_11185.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11185_ok : Leaf.okPart base3_11185 [] base3_11185_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11185_chunk0 : Leaf.unkPartM base3_11185_leaf base3_11185_leafM (List.take 32 base3_11185_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11185_chunk1 : Leaf.unkPartM base3_11185_leaf base3_11185_leafM (List.take 32 (List.drop 32 base3_11185_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11185_chunk2 : Leaf.unkPartM base3_11185_leaf base3_11185_leafM (List.take 32 (List.drop 64 base3_11185_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11185_chunk3 : Leaf.unkPartM base3_11185_leaf base3_11185_leafM (List.take 32 (List.drop 96 base3_11185_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11185_rest : Leaf.restPart base3_11185 base3_11185_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11185_checked : Leaf.check base3_11185 [] base3_11185_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11185) (ok := base3_11185_leaf) (chunks := [(List.take 32 base3_11185_U), (List.take 32 (List.drop 32 base3_11185_U)), (List.take 32 (List.drop 64 base3_11185_U)), (List.take 32 (List.drop 96 base3_11185_U))]) base3_11185_ok rfl ?_ base3_11185_leafM_ok ?_ base3_11185_rest
  · rw [base3_11185_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11185_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11185_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11185_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11185_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11186. A private group that is empty is not listed. -/
def base3_11186 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {0, 4}, {1, 4}, {3, 5}, {4, 5}, {2, 3, 5}, {2, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11186_nz : NeZero base3_11186.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11186_U : List (Fin base3_11186.n × Fin base3_11186.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15))]

theorem base3_11186_unknowns : base3_11186.unknownList = base3_11186_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11186_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 1), 2), (.pos (.cap 2), 2),
    (.pos (.cap 7), 1), (.pos (.paircap 5 7), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 3),
    (.pos (.floor {0, 3} [0, 1, 4, 8]), 1), (.pos (.floor {1, 2} [0, 2, 3]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1),
    (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 8]), 1), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 9, 10]), 2), (.pos (.contact 0 3), 1),
    (.pos (.contact 0 6), 1), (.pos (.pair 1 3 (none : Option (Fin 15))), 1), (.pos (.pair 2 6 (none : Option (Fin 15))), 1),
    (.pos (.sees 0 3 [4, 8, 11, 13]), 1), (.pos (.sees 0 4 [5, 9, 10, 12, 14]), 1), (.pos (.sees 0 5 [6, 11, 12, 13, 14]), 2),
    (.pos (.sees 1 5 [6, 11, 12, 13, 14]), 2), (.pos (.sees 2 3 [4, 8, 11, 13]), 1), (.pos (.sees 2 5 [6, 11, 12, 13, 14]), 1),
    (.pos (.sees 12 1 [2, 7, 10]), 1), (.pos (.sees 14 1 [2, 7, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11186_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [275], [13], [143], [407], [1703], [], [], [], [], [10512], [22048], [30784], [30784], [10512], [30784], [1156], [1156]]

/-- The masks are those of the entries. -/
theorem base3_11186_leafM_ok : base3_11186_leafM = base3_11186_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11186_plainE : base3_11186.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11186_inj : Function.Injective base3_11186.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11186_ok : Leaf.okPart base3_11186 [] base3_11186_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11186_chunk0 : Leaf.unkPartM base3_11186_leaf base3_11186_leafM (List.take 32 base3_11186_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11186_chunk1 : Leaf.unkPartM base3_11186_leaf base3_11186_leafM (List.take 32 (List.drop 32 base3_11186_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11186_chunk2 : Leaf.unkPartM base3_11186_leaf base3_11186_leafM (List.take 32 (List.drop 64 base3_11186_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11186_chunk3 : Leaf.unkPartM base3_11186_leaf base3_11186_leafM (List.take 32 (List.drop 96 base3_11186_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_11186_chunk4 : Leaf.unkPartM base3_11186_leaf base3_11186_leafM (List.take 32 (List.drop 128 base3_11186_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11186_rest : Leaf.restPart base3_11186 base3_11186_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11186_checked : Leaf.check base3_11186 [] base3_11186_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11186) (ok := base3_11186_leaf) (chunks := [(List.take 32 base3_11186_U), (List.take 32 (List.drop 32 base3_11186_U)), (List.take 32 (List.drop 64 base3_11186_U)), (List.take 32 (List.drop 96 base3_11186_U)), (List.take 32 (List.drop 128 base3_11186_U))]) base3_11186_ok rfl ?_ base3_11186_leafM_ok ?_ base3_11186_rest
  · rw [base3_11186_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11186_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11186_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11186_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11186_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11186_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11187. A private group that is empty is not listed. -/
def base3_11187 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {0, 4}, {1, 5}, {3, 5}, {4, 5}, {2, 3, 4}, {2, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11187_nz : NeZero base3_11187.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11187_U : List (Fin base3_11187.n × Fin base3_11187.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (6 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15))]

theorem base3_11187_unknowns : base3_11187.unknownList = base3_11187_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11187_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 1), 2), (.pos (.cap 2), 1),
    (.pos (.cap 7), 1), (.pos (.paircap 7 13), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 3),
    (.pos (.floor {0, 3} [0, 1, 4, 8]), 1), (.pos (.floor {0, 4} [0, 1, 5, 9]), 1), (.pos (.floor {1, 5} [0, 2, 6, 10]), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 8]), 1), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 9]), 1),
    (.pos (.contact 0 3), 2), (.pos (.nosilent 0 7 1 2), 1), (.pos (.pair 1 3 (none : Option (Fin 15))), 1),
    (.pos (.sees 0 3 [4, 8, 11, 13]), 1), (.pos (.sees 0 4 [5, 9, 12, 13, 14]), 1), (.pos (.sees 0 5 [6, 10, 11, 12, 14]), 2),
    (.pos (.sees 1 5 [6, 10, 11, 12, 14]), 2), (.pos (.sees 11 1 [2, 7, 10]), 1), (.pos (.sees 12 1 [2, 7, 10]), 1),
    (.pos (.sees 13 0 [1, 7, 8, 9]), 2), (.pos (.sees 14 1 [2, 7, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11187_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [275], [547], [1093], [143], [407], [679], [], [], [], [10512], [29216], [23616], [23616], [1156], [1156], [898], [1156]]

/-- The masks are those of the entries. -/
theorem base3_11187_leafM_ok : base3_11187_leafM = base3_11187_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11187_plainE : base3_11187.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11187_inj : Function.Injective base3_11187.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11187_ok : Leaf.okPart base3_11187 [] base3_11187_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11187_chunk0 : Leaf.unkPartM base3_11187_leaf base3_11187_leafM (List.take 32 base3_11187_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11187_chunk1 : Leaf.unkPartM base3_11187_leaf base3_11187_leafM (List.take 32 (List.drop 32 base3_11187_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11187_chunk2 : Leaf.unkPartM base3_11187_leaf base3_11187_leafM (List.take 32 (List.drop 64 base3_11187_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11187_chunk3 : Leaf.unkPartM base3_11187_leaf base3_11187_leafM (List.take 32 (List.drop 96 base3_11187_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_11187_chunk4 : Leaf.unkPartM base3_11187_leaf base3_11187_leafM (List.take 32 (List.drop 128 base3_11187_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11187_rest : Leaf.restPart base3_11187 base3_11187_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11187_checked : Leaf.check base3_11187 [] base3_11187_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11187) (ok := base3_11187_leaf) (chunks := [(List.take 32 base3_11187_U), (List.take 32 (List.drop 32 base3_11187_U)), (List.take 32 (List.drop 64 base3_11187_U)), (List.take 32 (List.drop 96 base3_11187_U)), (List.take 32 (List.drop 128 base3_11187_U))]) base3_11187_ok rfl ?_ base3_11187_leafM_ok ?_ base3_11187_rest
  · rw [base3_11187_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11187_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11187_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11187_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11187_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11187_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11188. A private group that is empty is not listed. -/
def base3_11188 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {0, 4}, {1, 5}, {3, 4}, {4, 5}, {2, 3, 5}, {2, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11188_nz : NeZero base3_11188.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11188_U : List (Fin base3_11188.n × Fin base3_11188.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15))]

theorem base3_11188_unknowns : base3_11188.unknownList = base3_11188_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11188_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 1), 2), (.pos (.cap 2), 1),
    (.pos (.cap 7), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 3), (.pos (.floor {0, 3} [0, 1, 4, 8]), 1),
    (.pos (.floor {0, 4} [0, 1, 5, 9]), 1), (.pos (.floor {1, 5} [0, 2, 6, 10]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1),
    (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 8]), 1), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 9]), 1), (.pos (.contact 0 3), 2),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.pair 1 3 (none : Option (Fin 15))), 1), (.pos (.sees 0 3 [4, 8, 11, 13]), 1),
    (.pos (.sees 0 4 [5, 9, 11, 12, 14]), 1), (.pos (.sees 0 5 [6, 10, 12, 13, 14]), 2), (.pos (.sees 1 5 [6, 10, 12, 13, 14]), 2),
    (.pos (.sees 11 0 [1, 7, 8, 9]), 1), (.pos (.sees 12 1 [2, 7, 10]), 1), (.pos (.sees 13 1 [2, 7, 10]), 1),
    (.pos (.sees 14 1 [2, 7, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11188_leafM : List (List ℕ) :=
  [[], [], [], [], [], [275], [547], [1093], [143], [407], [679], [], [], [], [10512], [23072], [29760], [29760], [898], [1156], [1156], [1156]]

/-- The masks are those of the entries. -/
theorem base3_11188_leafM_ok : base3_11188_leafM = base3_11188_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11188_plainE : base3_11188.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11188_inj : Function.Injective base3_11188.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11188_ok : Leaf.okPart base3_11188 [] base3_11188_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11188_chunk0 : Leaf.unkPartM base3_11188_leaf base3_11188_leafM (List.take 32 base3_11188_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11188_chunk1 : Leaf.unkPartM base3_11188_leaf base3_11188_leafM (List.take 32 (List.drop 32 base3_11188_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11188_chunk2 : Leaf.unkPartM base3_11188_leaf base3_11188_leafM (List.take 32 (List.drop 64 base3_11188_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11188_chunk3 : Leaf.unkPartM base3_11188_leaf base3_11188_leafM (List.take 32 (List.drop 96 base3_11188_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_11188_chunk4 : Leaf.unkPartM base3_11188_leaf base3_11188_leafM (List.take 32 (List.drop 128 base3_11188_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11188_rest : Leaf.restPart base3_11188 base3_11188_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11188_checked : Leaf.check base3_11188 [] base3_11188_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11188) (ok := base3_11188_leaf) (chunks := [(List.take 32 base3_11188_U), (List.take 32 (List.drop 32 base3_11188_U)), (List.take 32 (List.drop 64 base3_11188_U)), (List.take 32 (List.drop 96 base3_11188_U)), (List.take 32 (List.drop 128 base3_11188_U))]) base3_11188_ok rfl ?_ base3_11188_leafM_ok ?_ base3_11188_rest
  · rw [base3_11188_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11188_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11188_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11188_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11188_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11188_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11189. A private group that is empty is not listed. -/
def base3_11189 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {1, 3}, {2, 5}, {4, 5}, {2, 3, 4}, {2, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11189_nz : NeZero base3_11189.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11189_U : List (Fin base3_11189.n × Fin base3_11189.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base3_11189_unknowns : base3_11189.unknownList = base3_11189_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11189_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.cap 4), 1), (.pos (.cap 6), 1), (.pos (.paircap 5 10), 1),
    (.pos (.paircap 7 12), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 4), (.pos (.floor {0, 3} [0, 1, 4, 8]), 1),
    (.pos (.floor {1, 2} [0, 2, 3]), 1), (.pos (.floor {1, 3} [0, 2, 4, 9]), 2), (.pos (.floor {2, 5} [0, 3, 6, 10]), 1),
    (.pos (.floor {3, 5} [0, 4, 6]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.impossibleFloor {0, 1, 3} [0, 1, 2, 4, 7, 8, 9]), 4),
    (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 10, 11, 12, 13]), 1), (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1), (.pos (.contact 0 6), 2), (.pos (.nosilent 0 7 1 2), 3),
    (.pos (.nosilent 0 8 1 4), 3), (.pos (.pair 1 6 (none : Option (Fin 14))), 1), (.pos (.nosilent 0 9 2 4), 2),
    (.pos (.pair 2 5 (none : Option (Fin 14))), 1), (.pos (.sees 0 4 [5, 11, 12, 13]), 3), (.pos (.sees 2 5 [6, 10, 11, 13]), 1),
    (.pos (.sees 3 3 [4, 8, 9, 12]), 1), (.pos (.sees 6 1 [2, 7, 9]), 1), (.pos (.sees 8 1 [2, 7, 9]), 1),
    (.pos (.sees 12 1 [2, 7, 9]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11189_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [275], [13], [533], [1097], [81], [143], [], [15481], [], [], [], [], [], [], [], [], [], [14368], [11328], [4880], [644], [644], [644]]

/-- The masks are those of the entries. -/
theorem base3_11189_leafM_ok : base3_11189_leafM = base3_11189_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11189_plainE : base3_11189.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11189_inj : Function.Injective base3_11189.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11189_ok : Leaf.okPart base3_11189 [] base3_11189_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11189_chunk0 : Leaf.unkPartM base3_11189_leaf base3_11189_leafM (List.take 32 base3_11189_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11189_chunk1 : Leaf.unkPartM base3_11189_leaf base3_11189_leafM (List.take 32 (List.drop 32 base3_11189_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11189_chunk2 : Leaf.unkPartM base3_11189_leaf base3_11189_leafM (List.take 32 (List.drop 64 base3_11189_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11189_chunk3 : Leaf.unkPartM base3_11189_leaf base3_11189_leafM (List.take 32 (List.drop 96 base3_11189_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_11189_chunk4 : Leaf.unkPartM base3_11189_leaf base3_11189_leafM (List.take 32 (List.drop 128 base3_11189_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11189_rest : Leaf.restPart base3_11189 base3_11189_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11189_checked : Leaf.check base3_11189 [] base3_11189_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11189) (ok := base3_11189_leaf) (chunks := [(List.take 32 base3_11189_U), (List.take 32 (List.drop 32 base3_11189_U)), (List.take 32 (List.drop 64 base3_11189_U)), (List.take 32 (List.drop 96 base3_11189_U)), (List.take 32 (List.drop 128 base3_11189_U))]) base3_11189_ok rfl ?_ base3_11189_leafM_ok ?_ base3_11189_rest
  · rw [base3_11189_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11189_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11189_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11189_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11189_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11189_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11190. A private group that is empty is not listed. -/
def base3_11190 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {1, 3}, {3, 5}, {4, 5}, {2, 3, 4}, {2, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11190_nz : NeZero base3_11190.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11190_U : List (Fin base3_11190.n × Fin base3_11190.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base3_11190_unknowns : base3_11190.unknownList = base3_11190_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11190_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 4), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {0, 3} [0, 1, 4, 8]), 1), (.pos (.floor {1, 3} [0, 2, 4, 9]), 1),
    (.pos (.floor {3, 5} [0, 4, 6, 10]), 1), (.pos (.impossibleFloor {0, 1, 3} [0, 1, 2, 4, 7, 8, 9]), 2), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1), (.pos (.contact 0 6), 1),
    (.pos (.nosilent 0 7 1 2), 2), (.pos (.nosilent 0 8 1 4), 1), (.pos (.nosilent 0 9 2 4), 1),
    (.pos (.pair 3 4 (none : Option (Fin 14))), 1), (.pos (.sees 0 4 [5, 11, 12, 13]), 2), (.pos (.sees 4 4 [5, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11190_leafM : List (List ℕ) :=
  [[], [], [9], [], [275], [533], [1105], [], [], [], [], [], [], [], [], [], [14368], [14368]]

/-- The masks are those of the entries. -/
theorem base3_11190_leafM_ok : base3_11190_leafM = base3_11190_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11190_plainE : base3_11190.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11190_inj : Function.Injective base3_11190.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11190_ok : Leaf.okPart base3_11190 [] base3_11190_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11190_chunk0 : Leaf.unkPartM base3_11190_leaf base3_11190_leafM (List.take 32 base3_11190_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11190_chunk1 : Leaf.unkPartM base3_11190_leaf base3_11190_leafM (List.take 32 (List.drop 32 base3_11190_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11190_chunk2 : Leaf.unkPartM base3_11190_leaf base3_11190_leafM (List.take 32 (List.drop 64 base3_11190_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11190_chunk3 : Leaf.unkPartM base3_11190_leaf base3_11190_leafM (List.take 32 (List.drop 96 base3_11190_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11190_rest : Leaf.restPart base3_11190 base3_11190_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11190_checked : Leaf.check base3_11190 [] base3_11190_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11190) (ok := base3_11190_leaf) (chunks := [(List.take 32 base3_11190_U), (List.take 32 (List.drop 32 base3_11190_U)), (List.take 32 (List.drop 64 base3_11190_U)), (List.take 32 (List.drop 96 base3_11190_U))]) base3_11190_ok rfl ?_ base3_11190_leafM_ok ?_ base3_11190_rest
  · rw [base3_11190_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11190_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11190_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11190_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11190_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11191. A private group that is empty is not listed. -/
def base3_11191 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {1, 3}, {4, 5}, {2, 3, 4}, {2, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 3, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11191_nz : NeZero base3_11191.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11191_U : List (Fin base3_11191.n × Fin base3_11191.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (6 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (9 : Fin 13))]

theorem base3_11191_unknowns : base3_11191.unknownList = base3_11191_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11191_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 4), 1), (.pos (.paircap 5 6), 2),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {0, 3} [0, 1, 4, 8]), 1), (.pos (.floor {1, 3} [0, 2, 4, 9]), 1),
    (.pos (.floor {4, 5} [0, 5, 6, 10]), 1), (.pos (.impossibleFloor {0, 1, 3} [0, 1, 2, 4, 7, 8, 9]), 2), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 10]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 2),
    (.pos (.nosilent 0 7 1 2), 2), (.pos (.nosilent 0 8 1 4), 1), (.pos (.nosilent 0 9 2 4), 1),
    (.pos (.sees 4 2 [3, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11191_leafM : List (List ℕ) :=
  [[], [], [], [], [275], [533], [1121], [], [1137], [], [], [], [], [], [], [6152]]

/-- The masks are those of the entries. -/
theorem base3_11191_leafM_ok : base3_11191_leafM = base3_11191_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11191_plainE : base3_11191.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11191_inj : Function.Injective base3_11191.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11191_ok : Leaf.okPart base3_11191 [] base3_11191_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11191_chunk0 : Leaf.unkPartM base3_11191_leaf base3_11191_leafM (List.take 32 base3_11191_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11191_chunk1 : Leaf.unkPartM base3_11191_leaf base3_11191_leafM (List.take 32 (List.drop 32 base3_11191_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11191_chunk2 : Leaf.unkPartM base3_11191_leaf base3_11191_leafM (List.take 32 (List.drop 64 base3_11191_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11191_chunk3 : Leaf.unkPartM base3_11191_leaf base3_11191_leafM (List.take 32 (List.drop 96 base3_11191_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11191_rest : Leaf.restPart base3_11191 base3_11191_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11191_checked : Leaf.check base3_11191 [] base3_11191_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11191) (ok := base3_11191_leaf) (chunks := [(List.take 32 base3_11191_U), (List.take 32 (List.drop 32 base3_11191_U)), (List.take 32 (List.drop 64 base3_11191_U)), (List.take 32 (List.drop 96 base3_11191_U))]) base3_11191_ok rfl ?_ base3_11191_leafM_ok ?_ base3_11191_rest
  · rw [base3_11191_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11191_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11191_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11191_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11191_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11192. A private group that is empty is not listed. -/
def base3_11192 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {2, 3}, {2, 5}, {4, 5}, {1, 3, 4}, {1, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11192_nz : NeZero base3_11192.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11192_U : List (Fin base3_11192.n × Fin base3_11192.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base3_11192_unknowns : base3_11192.unknownList = base3_11192_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11192_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 3), 1),
    (.pos (.floor {3} [0, 4]), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {2, 5} [0, 3, 6, 10]), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 8, 9]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.nosilent 0 8 1 4), 1), (.pos (.pair 1 5 (none : Option (Fin 14))), 1), (.pos (.nosilent 0 9 3 4), 1),
    (.pos (.sees 0 4 [5, 11, 12, 13]), 1), (.pos (.sees 0 5 [6, 10, 11, 13]), 1), (.pos (.sees 1 5 [6, 10, 11, 13]), 1),
    (.pos (.sees 3 4 [5, 11, 12, 13]), 1), (.pos (.sees 12 0 [1, 7, 8]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11192_leafM : List (List ℕ) :=
  [[], [], [], [17], [], [1097], [143], [795], [], [], [], [], [], [], [], [14368], [11328], [11328], [14368], [386]]

/-- The masks are those of the entries. -/
theorem base3_11192_leafM_ok : base3_11192_leafM = base3_11192_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11192_plainE : base3_11192.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11192_inj : Function.Injective base3_11192.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11192_ok : Leaf.okPart base3_11192 [] base3_11192_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11192_chunk0 : Leaf.unkPartM base3_11192_leaf base3_11192_leafM (List.take 32 base3_11192_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11192_chunk1 : Leaf.unkPartM base3_11192_leaf base3_11192_leafM (List.take 32 (List.drop 32 base3_11192_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11192_chunk2 : Leaf.unkPartM base3_11192_leaf base3_11192_leafM (List.take 32 (List.drop 64 base3_11192_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11192_chunk3 : Leaf.unkPartM base3_11192_leaf base3_11192_leafM (List.take 32 (List.drop 96 base3_11192_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11192_rest : Leaf.restPart base3_11192 base3_11192_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11192_checked : Leaf.check base3_11192 [] base3_11192_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11192) (ok := base3_11192_leaf) (chunks := [(List.take 32 base3_11192_U), (List.take 32 (List.drop 32 base3_11192_U)), (List.take 32 (List.drop 64 base3_11192_U)), (List.take 32 (List.drop 96 base3_11192_U))]) base3_11192_ok rfl ?_ base3_11192_leafM_ok ?_ base3_11192_rest
  · rw [base3_11192_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11192_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11192_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11192_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11192_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11193. A private group that is empty is not listed. -/
def base3_11193 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {2, 4}, {2, 5}, {3, 5}, {4, 5}, {1, 3, 4}, {1, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11193_nz : NeZero base3_11193.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11193_U : List (Fin base3_11193.n × Fin base3_11193.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (6 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (8 : Fin 15))]

theorem base3_11193_unknowns : base3_11193.unknownList = base3_11193_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11193_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 3), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {0, 3} [0, 1, 4, 8]), 1), (.pos (.floor {2, 5} [0, 3, 6, 10]), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 9]), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.sees 0 3 [4, 8, 11, 13]), 1), (.pos (.sees 0 4 [5, 9, 12, 13, 14]), 1),
    (.pos (.sees 0 5 [6, 10, 11, 12, 14]), 1), (.pos (.sees 1 5 [6, 10, 11, 12, 14]), 1), (.pos (.sees 3 3 [4, 8, 11, 13]), 1),
    (.pos (.sees 12 2 [3, 9, 10]), 1), (.pos (.sees 13 0 [1, 7, 8]), 1), (.pos (.sees 14 2 [3, 9, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11193_leafM : List (List ℕ) :=
  [[], [], [], [], [275], [1097], [143], [555], [], [], [10512], [29216], [23616], [23616], [10512], [1544], [386], [1544]]

/-- The masks are those of the entries. -/
theorem base3_11193_leafM_ok : base3_11193_leafM = base3_11193_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11193_plainE : base3_11193.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11193_inj : Function.Injective base3_11193.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11193_ok : Leaf.okPart base3_11193 [] base3_11193_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11193_chunk0 : Leaf.unkPartM base3_11193_leaf base3_11193_leafM (List.take 32 base3_11193_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11193_chunk1 : Leaf.unkPartM base3_11193_leaf base3_11193_leafM (List.take 32 (List.drop 32 base3_11193_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11193_chunk2 : Leaf.unkPartM base3_11193_leaf base3_11193_leafM (List.take 32 (List.drop 64 base3_11193_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11193_chunk3 : Leaf.unkPartM base3_11193_leaf base3_11193_leafM (List.take 32 (List.drop 96 base3_11193_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_11193_chunk4 : Leaf.unkPartM base3_11193_leaf base3_11193_leafM (List.take 32 (List.drop 128 base3_11193_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11193_rest : Leaf.restPart base3_11193 base3_11193_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11193_checked : Leaf.check base3_11193 [] base3_11193_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11193) (ok := base3_11193_leaf) (chunks := [(List.take 32 base3_11193_U), (List.take 32 (List.drop 32 base3_11193_U)), (List.take 32 (List.drop 64 base3_11193_U)), (List.take 32 (List.drop 96 base3_11193_U)), (List.take 32 (List.drop 128 base3_11193_U))]) base3_11193_ok rfl ?_ base3_11193_leafM_ok ?_ base3_11193_rest
  · rw [base3_11193_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11193_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11193_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11193_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11193_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11193_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11194. A private group that is empty is not listed. -/
def base3_11194 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {2, 5}, {3, 4}, {4, 5}, {1, 3, 4}, {1, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 2, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11194_nz : NeZero base3_11194.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11194_U : List (Fin base3_11194.n × Fin base3_11194.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base3_11194_unknowns : base3_11194.unknownList = base3_11194_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11194_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 1), 2), (.pos (.cap 3), 2),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 3), (.pos (.floor {0, 3} [0, 1, 4, 8]), 2), (.pos (.floor {2, 5} [0, 3, 6, 9]), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 2), (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 9]), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1), (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.pair 1 3 (none : Option (Fin 14))), 1), (.pos (.pair 1 5 (none : Option (Fin 14))), 1), (.pos (.pair 3 5 (none : Option (Fin 14))), 2),
    (.pos (.sees 0 3 [4, 8, 10, 12]), 1), (.pos (.sees 0 4 [5, 10, 11, 12, 13]), 2), (.pos (.sees 0 5 [6, 9, 11, 13]), 1),
    (.pos (.sees 1 4 [5, 10, 11, 12, 13]), 1), (.pos (.sees 1 5 [6, 9, 11, 13]), 1), (.pos (.sees 3 3 [4, 8, 10, 12]), 2),
    (.pos (.sees 11 2 [3, 9]), 2), (.pos (.sees 12 0 [1, 7, 8]), 1), (.pos (.sees 13 2 [3, 9]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11194_leafM : List (List ℕ) :=
  [[], [], [], [], [275], [585], [143], [587], [], [], [], [], [], [], [], [5392], [15392], [10816], [15392], [10816], [5392], [520], [386], [520]]

/-- The masks are those of the entries. -/
theorem base3_11194_leafM_ok : base3_11194_leafM = base3_11194_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11194_plainE : base3_11194.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11194_inj : Function.Injective base3_11194.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11194_ok : Leaf.okPart base3_11194 [] base3_11194_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11194_chunk0 : Leaf.unkPartM base3_11194_leaf base3_11194_leafM (List.take 32 base3_11194_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11194_chunk1 : Leaf.unkPartM base3_11194_leaf base3_11194_leafM (List.take 32 (List.drop 32 base3_11194_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11194_chunk2 : Leaf.unkPartM base3_11194_leaf base3_11194_leafM (List.take 32 (List.drop 64 base3_11194_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11194_chunk3 : Leaf.unkPartM base3_11194_leaf base3_11194_leafM (List.take 32 (List.drop 96 base3_11194_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11194_rest : Leaf.restPart base3_11194 base3_11194_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11194_checked : Leaf.check base3_11194 [] base3_11194_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11194) (ok := base3_11194_leaf) (chunks := [(List.take 32 base3_11194_U), (List.take 32 (List.drop 32 base3_11194_U)), (List.take 32 (List.drop 64 base3_11194_U)), (List.take 32 (List.drop 96 base3_11194_U))]) base3_11194_ok rfl ?_ base3_11194_leafM_ok ?_ base3_11194_rest
  · rw [base3_11194_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11194_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11194_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11194_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11194_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11195. A private group that is empty is not listed. -/
def base3_11195 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {1, 4}, {3, 5}, {4, 5}, {2, 3, 5}, {2, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 2, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11195_nz : NeZero base3_11195.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11195_U : List (Fin base3_11195.n × Fin base3_11195.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base3_11195_unknowns : base3_11195.unknownList = base3_11195_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11195_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 2), 2),
    (.pos (.cap 7), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {1, 4} [0, 2, 5, 9]), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 8]), 1), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 9]), 1),
    (.pos (.contact 0 3), 1), (.pos (.contact 0 4), 1), (.pos (.nosilent 0 8 1 4), 1),
    (.pos (.pair 2 3 (none : Option (Fin 14))), 1), (.pos (.pair 2 4 (none : Option (Fin 14))), 1), (.pos (.sees 0 5 [6, 10, 11, 12, 13]), 2),
    (.pos (.sees 1 5 [6, 10, 11, 12, 13]), 1), (.pos (.sees 2 5 [6, 10, 11, 12, 13]), 2), (.pos (.sees 7 5 [6, 10, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11195_leafM : List (List ℕ) :=
  [[], [], [], [], [], [549], [143], [407], [679], [], [], [], [], [], [15424], [15424], [15424], [15424]]

/-- The masks are those of the entries. -/
theorem base3_11195_leafM_ok : base3_11195_leafM = base3_11195_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11195_plainE : base3_11195.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11195_inj : Function.Injective base3_11195.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11195_ok : Leaf.okPart base3_11195 [] base3_11195_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11195_chunk0 : Leaf.unkPartM base3_11195_leaf base3_11195_leafM (List.take 32 base3_11195_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11195_chunk1 : Leaf.unkPartM base3_11195_leaf base3_11195_leafM (List.take 32 (List.drop 32 base3_11195_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11195_chunk2 : Leaf.unkPartM base3_11195_leaf base3_11195_leafM (List.take 32 (List.drop 64 base3_11195_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11195_chunk3 : Leaf.unkPartM base3_11195_leaf base3_11195_leafM (List.take 32 (List.drop 96 base3_11195_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11195_rest : Leaf.restPart base3_11195 base3_11195_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11195_checked : Leaf.check base3_11195 [] base3_11195_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11195) (ok := base3_11195_leaf) (chunks := [(List.take 32 base3_11195_U), (List.take 32 (List.drop 32 base3_11195_U)), (List.take 32 (List.drop 64 base3_11195_U)), (List.take 32 (List.drop 96 base3_11195_U))]) base3_11195_ok rfl ?_ base3_11195_leafM_ok ?_ base3_11195_rest
  · rw [base3_11195_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11195_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11195_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11195_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11195_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11196. A private group that is empty is not listed. -/
def base3_11196 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {1, 4}, {1, 5}, {3, 5}, {4, 5}, {2, 3, 4}, {2, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11196_nz : NeZero base3_11196.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11196_U : List (Fin base3_11196.n × Fin base3_11196.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (6 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15))]

theorem base3_11196_unknowns : base3_11196.unknownList = base3_11196_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11196_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 1), 2), (.pos (.cap 2), 2),
    (.pos (.cap 7), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 4), (.pos (.floor {0, 2} [0, 1, 3]), 1),
    (.pos (.floor {0, 3} [0, 1, 4, 8]), 1), (.pos (.floor {1, 4} [0, 2, 5, 9]), 1), (.pos (.floor {1, 5} [0, 2, 6, 10]), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 8]), 1), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 9]), 1),
    (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7, 10]), 1), (.pos (.contact 0 3), 2), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.sees 0 3 [4, 8, 11, 13]), 2), (.pos (.sees 0 4 [5, 9, 12, 13, 14]), 2), (.pos (.sees 0 5 [6, 10, 11, 12, 14]), 2),
    (.pos (.sees 1 4 [5, 9, 12, 13, 14]), 1), (.pos (.sees 1 5 [6, 10, 11, 12, 14]), 1), (.pos (.sees 2 2 [3, 13, 14]), 1),
    (.pos (.sees 2 3 [4, 8, 11, 13]), 1), (.pos (.sees 11 0 [1, 7, 8]), 1), (.pos (.sees 12 1 [2, 7, 9, 10]), 1),
    (.pos (.sees 13 0 [1, 7, 8]), 1), (.pos (.sees 14 1 [2, 7, 9, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11196_leafM : List (List ℕ) :=
  [[], [], [], [], [], [11], [275], [549], [1093], [143], [407], [679], [1223], [], [], [10512], [29216], [23616], [29216], [23616], [24584], [10512], [386], [1668], [386], [1668]]

/-- The masks are those of the entries. -/
theorem base3_11196_leafM_ok : base3_11196_leafM = base3_11196_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11196_plainE : base3_11196.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11196_inj : Function.Injective base3_11196.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11196_ok : Leaf.okPart base3_11196 [] base3_11196_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11196_chunk0 : Leaf.unkPartM base3_11196_leaf base3_11196_leafM (List.take 32 base3_11196_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11196_chunk1 : Leaf.unkPartM base3_11196_leaf base3_11196_leafM (List.take 32 (List.drop 32 base3_11196_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11196_chunk2 : Leaf.unkPartM base3_11196_leaf base3_11196_leafM (List.take 32 (List.drop 64 base3_11196_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11196_chunk3 : Leaf.unkPartM base3_11196_leaf base3_11196_leafM (List.take 32 (List.drop 96 base3_11196_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_11196_chunk4 : Leaf.unkPartM base3_11196_leaf base3_11196_leafM (List.take 32 (List.drop 128 base3_11196_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11196_rest : Leaf.restPart base3_11196 base3_11196_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11196_checked : Leaf.check base3_11196 [] base3_11196_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11196) (ok := base3_11196_leaf) (chunks := [(List.take 32 base3_11196_U), (List.take 32 (List.drop 32 base3_11196_U)), (List.take 32 (List.drop 64 base3_11196_U)), (List.take 32 (List.drop 96 base3_11196_U)), (List.take 32 (List.drop 128 base3_11196_U))]) base3_11196_ok rfl ?_ base3_11196_leafM_ok ?_ base3_11196_rest
  · rw [base3_11196_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11196_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11196_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11196_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11196_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11196_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11197. A private group that is empty is not listed. -/
def base3_11197 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {1, 4}, {2, 3}, {4, 5}, {2, 3, 5}, {2, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11197_nz : NeZero base3_11197.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11197_U : List (Fin base3_11197.n × Fin base3_11197.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base3_11197_unknowns : base3_11197.unknownList = base3_11197_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11197_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 1), (.pos (.cap 4), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {1, 2} [0, 2, 3]), 1), (.pos (.floor {2, 3} [0, 3, 4, 10]), 1),
    (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 8]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 1 4), 1),
    (.pos (.nosilent 0 10 3 4), 1), (.pos (.sees 0 5 [6, 11, 12, 13]), 2), (.pos (.sees 2 5 [6, 11, 12, 13]), 1),
    (.pos (.sees 4 5 [6, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11197_leafM : List (List ℕ) :=
  [[], [], [], [], [13], [1049], [407], [565], [], [], [], [], [], [14400], [14400], [14400]]

/-- The masks are those of the entries. -/
theorem base3_11197_leafM_ok : base3_11197_leafM = base3_11197_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11197_plainE : base3_11197.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11197_inj : Function.Injective base3_11197.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11197_ok : Leaf.okPart base3_11197 [] base3_11197_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11197_chunk0 : Leaf.unkPartM base3_11197_leaf base3_11197_leafM (List.take 32 base3_11197_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11197_chunk1 : Leaf.unkPartM base3_11197_leaf base3_11197_leafM (List.take 32 (List.drop 32 base3_11197_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11197_chunk2 : Leaf.unkPartM base3_11197_leaf base3_11197_leafM (List.take 32 (List.drop 64 base3_11197_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11197_chunk3 : Leaf.unkPartM base3_11197_leaf base3_11197_leafM (List.take 32 (List.drop 96 base3_11197_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_11197_chunk4 : Leaf.unkPartM base3_11197_leaf base3_11197_leafM (List.take 32 (List.drop 128 base3_11197_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11197_rest : Leaf.restPart base3_11197 base3_11197_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11197_checked : Leaf.check base3_11197 [] base3_11197_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11197) (ok := base3_11197_leaf) (chunks := [(List.take 32 base3_11197_U), (List.take 32 (List.drop 32 base3_11197_U)), (List.take 32 (List.drop 64 base3_11197_U)), (List.take 32 (List.drop 96 base3_11197_U)), (List.take 32 (List.drop 128 base3_11197_U))]) base3_11197_ok rfl ?_ base3_11197_leafM_ok ?_ base3_11197_rest
  · rw [base3_11197_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11197_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11197_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11197_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11197_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11197_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11198. A private group that is empty is not listed. -/
def base3_11198 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {1, 4}, {2, 5}, {3, 5}, {4, 5}, {2, 3, 4}, {2, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11198_nz : NeZero base3_11198.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11198_U : List (Fin base3_11198.n × Fin base3_11198.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (6 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15))]

theorem base3_11198_unknowns : base3_11198.unknownList = base3_11198_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11198_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 5), (.pos (.cap 2), 2), (.pos (.cap 4), 2),
    (.pos (.paircap 7 13), 2), (.pos (.floor {3} [0, 4]), 2), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 5),
    (.pos (.floor {1, 2} [0, 2, 3]), 2), (.pos (.floor {1, 4} [0, 2, 5, 9]), 2), (.pos (.floor {3, 5} [0, 4, 6, 11]), 2),
    (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 8]), 2), (.pos (.contact 0 1), 3), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 3), (.pos (.contact 0 6), 1), (.pos (.nosilent 0 7 1 2), 3),
    (.pos (.nosilent 0 8 1 4), 2), (.pos (.pair 2 4 (none : Option (Fin 15))), 2), (.pos (.pair 3 4 (none : Option (Fin 15))), 2),
    (.pos (.sees 0 3 [4, 8, 11, 13]), 1), (.pos (.sees 0 4 [5, 9, 12, 13, 14]), 3), (.pos (.sees 0 5 [6, 10, 11, 12, 14]), 2),
    (.pos (.sees 2 5 [6, 10, 11, 12, 14]), 2), (.pos (.sees 4 4 [5, 9, 12, 13, 14]), 2), (.pos (.sees 13 1 [2, 7, 9]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11198_leafM : List (List ℕ) :=
  [[], [], [], [], [17], [], [13], [549], [2129], [407], [], [], [], [], [], [], [], [], [10512], [29216], [23616], [23616], [29216], [644]]

/-- The masks are those of the entries. -/
theorem base3_11198_leafM_ok : base3_11198_leafM = base3_11198_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11198_plainE : base3_11198.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11198_inj : Function.Injective base3_11198.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11198_ok : Leaf.okPart base3_11198 [] base3_11198_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11198_chunk0 : Leaf.unkPartM base3_11198_leaf base3_11198_leafM (List.take 32 base3_11198_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11198_chunk1 : Leaf.unkPartM base3_11198_leaf base3_11198_leafM (List.take 32 (List.drop 32 base3_11198_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11198_chunk2 : Leaf.unkPartM base3_11198_leaf base3_11198_leafM (List.take 32 (List.drop 64 base3_11198_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11198_chunk3 : Leaf.unkPartM base3_11198_leaf base3_11198_leafM (List.take 32 (List.drop 96 base3_11198_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_11198_chunk4 : Leaf.unkPartM base3_11198_leaf base3_11198_leafM (List.take 32 (List.drop 128 base3_11198_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11198_rest : Leaf.restPart base3_11198 base3_11198_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11198_checked : Leaf.check base3_11198 [] base3_11198_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11198) (ok := base3_11198_leaf) (chunks := [(List.take 32 base3_11198_U), (List.take 32 (List.drop 32 base3_11198_U)), (List.take 32 (List.drop 64 base3_11198_U)), (List.take 32 (List.drop 96 base3_11198_U)), (List.take 32 (List.drop 128 base3_11198_U))]) base3_11198_ok rfl ?_ base3_11198_leafM_ok ?_ base3_11198_rest
  · rw [base3_11198_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11198_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11198_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11198_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11198_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11198_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 11199. A private group that is empty is not listed. -/
def base3_11199 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {1, 4}, {3, 5}, {4, 5}, {2, 3, 4}, {2, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 2, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_11199_nz : NeZero base3_11199.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_11199_U : List (Fin base3_11199.n × Fin base3_11199.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base3_11199_unknowns : base3_11199.unknownList = base3_11199_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_11199_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 4), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1),
    (.pos (.floor {0, 3} [0, 1, 4, 8]), 1), (.pos (.floor {3, 5} [0, 4, 6, 10]), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.pair 2 4 (none : Option (Fin 14))), 1),
    (.pos (.pair 3 4 (none : Option (Fin 14))), 1), (.pos (.sees 0 4 [5, 9, 11, 12, 13]), 1), (.pos (.sees 4 4 [5, 9, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_11199_leafM : List (List ℕ) :=
  [[], [], [], [275], [1105], [], [], [], [], [], [14880], [14880]]

/-- The masks are those of the entries. -/
theorem base3_11199_leafM_ok : base3_11199_leafM = base3_11199_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_11199_plainE : base3_11199.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_11199_inj : Function.Injective base3_11199.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_11199_ok : Leaf.okPart base3_11199 [] base3_11199_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_11199_chunk0 : Leaf.unkPartM base3_11199_leaf base3_11199_leafM (List.take 32 base3_11199_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_11199_chunk1 : Leaf.unkPartM base3_11199_leaf base3_11199_leafM (List.take 32 (List.drop 32 base3_11199_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_11199_chunk2 : Leaf.unkPartM base3_11199_leaf base3_11199_leafM (List.take 32 (List.drop 64 base3_11199_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_11199_chunk3 : Leaf.unkPartM base3_11199_leaf base3_11199_leafM (List.take 32 (List.drop 96 base3_11199_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_11199_rest : Leaf.restPart base3_11199 base3_11199_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_11199_checked : Leaf.check base3_11199 [] base3_11199_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_11199) (ok := base3_11199_leaf) (chunks := [(List.take 32 base3_11199_U), (List.take 32 (List.drop 32 base3_11199_U)), (List.take 32 (List.drop 64 base3_11199_U)), (List.take 32 (List.drop 96 base3_11199_U))]) base3_11199_ok rfl ?_ base3_11199_leafM_ok ?_ base3_11199_rest
  · rw [base3_11199_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11199_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11199_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_11199_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_11199_chunk3

end Erdos151
