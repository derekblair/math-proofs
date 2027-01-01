import MathProofs.Erdos151.RamseyClassFast

/-! Representatives 320 to 339 of the count triple (7, 19, 37) at 131 edges.
Every representative is a configuration with one leaf whose certificate the kernel
checks in parts: the entries, the unknowns in chunks (by the values of their positions and
the bit masks of their lists), and the remaining conditions. The unknowns are listed once;
the chunks are cuts of that list. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
representative 320. A private group that is empty is not listed. -/
def base3_0320 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {1, 4}, {2, 5}, {3, 5}, {4, 5}, {0, 1, 2}, {0, 3, 4}],
   [7, 4, 4, 4, 3, 2, 2, 2, 1, 2, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0320_nz : NeZero base3_0320.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0320_U : List (Fin base3_0320.n × Fin base3_0320.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (7 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (1 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (6 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (6 : Fin 13)), ((12 : Fin 13), (8 : Fin 13))]

theorem base3_0320_unknowns : base3_0320.unknownList = base3_0320_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0320_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 6), 1), (.pos (.floor {2, 5} [0, 3, 6, 8]), 1),
    (.pos (.floor {3, 5} [0, 4, 6, 9]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.pair 1 6 (none : Option (Fin 13))), 1), (.pos (.pair 2 6 (none : Option (Fin 13))), 1), (.pos (.sees 0 4 [5, 7, 10, 12]), 1),
    (.pos (.sees 6 4 [5, 7, 10, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0320_leafM : List (List ℕ) :=
  [[], [], [329], [593], [], [], [], [], [5280], [5280]]

/-- The masks are those of the entries. -/
theorem base3_0320_leafM_ok : base3_0320_leafM = base3_0320_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0320_plainE : base3_0320.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0320_inj : Function.Injective base3_0320.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0320_ok : Leaf.okPart base3_0320 [] base3_0320_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0320_chunk0 : Leaf.unkPartM base3_0320_leaf base3_0320_leafM (List.take 32 base3_0320_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0320_chunk1 : Leaf.unkPartM base3_0320_leaf base3_0320_leafM (List.take 32 (List.drop 32 base3_0320_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0320_chunk2 : Leaf.unkPartM base3_0320_leaf base3_0320_leafM (List.take 32 (List.drop 64 base3_0320_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_0320_chunk3 : Leaf.unkPartM base3_0320_leaf base3_0320_leafM (List.take 32 (List.drop 96 base3_0320_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0320_rest : Leaf.restPart base3_0320 base3_0320_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0320_checked : Leaf.check base3_0320 [] base3_0320_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0320) (ok := base3_0320_leaf) (chunks := [(List.take 32 base3_0320_U), (List.take 32 (List.drop 32 base3_0320_U)), (List.take 32 (List.drop 64 base3_0320_U)), (List.take 32 (List.drop 96 base3_0320_U))]) base3_0320_ok rfl ?_ base3_0320_leafM_ok ?_ base3_0320_rest
  · rw [base3_0320_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0320_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0320_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0320_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0320_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 321. A private group that is empty is not listed. -/
def base3_0321 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {1, 4}, {1, 5}, {2, 4}, {3, 5}, {4, 5}, {0, 1, 2}, {0, 3, 4}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 2, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0321_nz : NeZero base3_0321.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0321_U : List (Fin base3_0321.n × Fin base3_0321.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (7 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (1 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base3_0321_unknowns : base3_0321.unknownList = base3_0321_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0321_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 6), 1), (.pos (.floor {1, 5} [0, 2, 6, 8]), 1),
    (.pos (.floor {3, 5} [0, 4, 6, 10]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 3), 1),
    (.pos (.pair 1 6 (none : Option (Fin 14))), 1), (.pos (.pair 3 6 (none : Option (Fin 14))), 1), (.pos (.sees 0 4 [5, 7, 9, 11, 13]), 1),
    (.pos (.sees 6 4 [5, 7, 9, 11, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0321_leafM : List (List ℕ) :=
  [[], [], [325], [1105], [], [], [], [], [10912], [10912]]

/-- The masks are those of the entries. -/
theorem base3_0321_leafM_ok : base3_0321_leafM = base3_0321_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0321_plainE : base3_0321.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0321_inj : Function.Injective base3_0321.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0321_ok : Leaf.okPart base3_0321 [] base3_0321_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0321_chunk0 : Leaf.unkPartM base3_0321_leaf base3_0321_leafM (List.take 32 base3_0321_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0321_chunk1 : Leaf.unkPartM base3_0321_leaf base3_0321_leafM (List.take 32 (List.drop 32 base3_0321_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0321_chunk2 : Leaf.unkPartM base3_0321_leaf base3_0321_leafM (List.take 32 (List.drop 64 base3_0321_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_0321_chunk3 : Leaf.unkPartM base3_0321_leaf base3_0321_leafM (List.take 32 (List.drop 96 base3_0321_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0321_rest : Leaf.restPart base3_0321 base3_0321_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0321_checked : Leaf.check base3_0321 [] base3_0321_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0321) (ok := base3_0321_leaf) (chunks := [(List.take 32 base3_0321_U), (List.take 32 (List.drop 32 base3_0321_U)), (List.take 32 (List.drop 64 base3_0321_U)), (List.take 32 (List.drop 96 base3_0321_U))]) base3_0321_ok rfl ?_ base3_0321_leafM_ok ?_ base3_0321_rest
  · rw [base3_0321_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0321_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0321_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0321_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0321_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 322. A private group that is empty is not listed. -/
def base3_0322 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {1, 4}, {1, 5}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 2}, {0, 3, 4}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0322_nz : NeZero base3_0322.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0322_U : List (Fin base3_0322.n × Fin base3_0322.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (7 : Fin 15)), ((1 : Fin 15), (8 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (14 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (1 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (1 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (13 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (13 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (6 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (11 : Fin 15)), ((13 : Fin 15), (12 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (6 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (9 : Fin 15))]

theorem base3_0322_unknowns : base3_0322.unknownList = base3_0322_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0322_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 6), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.floor {1, 5} [0, 2, 6, 8]), 1), (.pos (.floor {2, 5} [0, 3, 6, 9]), 1), (.pos (.floor {3, 5} [0, 4, 6, 11]), 1),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.pair 1 6 (none : Option (Fin 15))), 1), (.pos (.sees 0 4 [5, 7, 10, 12, 14]), 2), (.pos (.sees 6 4 [5, 7, 10, 12, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0322_leafM : List (List ℕ) :=
  [[], [], [17], [325], [585], [2129], [], [], [], [], [21664], [21664]]

/-- The masks are those of the entries. -/
theorem base3_0322_leafM_ok : base3_0322_leafM = base3_0322_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0322_plainE : base3_0322.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0322_inj : Function.Injective base3_0322.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0322_ok : Leaf.okPart base3_0322 [] base3_0322_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0322_chunk0 : Leaf.unkPartM base3_0322_leaf base3_0322_leafM (List.take 32 base3_0322_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0322_chunk1 : Leaf.unkPartM base3_0322_leaf base3_0322_leafM (List.take 32 (List.drop 32 base3_0322_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0322_chunk2 : Leaf.unkPartM base3_0322_leaf base3_0322_leafM (List.take 32 (List.drop 64 base3_0322_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_0322_chunk3 : Leaf.unkPartM base3_0322_leaf base3_0322_leafM (List.take 32 (List.drop 96 base3_0322_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_0322_chunk4 : Leaf.unkPartM base3_0322_leaf base3_0322_leafM (List.take 32 (List.drop 128 base3_0322_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0322_rest : Leaf.restPart base3_0322 base3_0322_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0322_checked : Leaf.check base3_0322 [] base3_0322_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0322) (ok := base3_0322_leaf) (chunks := [(List.take 32 base3_0322_U), (List.take 32 (List.drop 32 base3_0322_U)), (List.take 32 (List.drop 64 base3_0322_U)), (List.take 32 (List.drop 96 base3_0322_U)), (List.take 32 (List.drop 128 base3_0322_U))]) base3_0322_ok rfl ?_ base3_0322_leafM_ok ?_ base3_0322_rest
  · rw [base3_0322_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0322_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0322_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0322_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0322_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0322_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 323. A private group that is empty is not listed. -/
def base3_0323 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {1, 4}, {2, 4}, {3, 5}, {4, 5}, {0, 1, 2}, {0, 3, 4}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 3, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0323_nz : NeZero base3_0323.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0323_U : List (Fin base3_0323.n × Fin base3_0323.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (7 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (1 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (6 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (6 : Fin 13))]

theorem base3_0323_unknowns : base3_0323.unknownList = base3_0323_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0323_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 4 6), 1), (.pos (.floor {1} [0, 2]), 1),
    (.pos (.floor {3, 5} [0, 4, 6, 9]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 3), 1),
    (.pos (.sees 0 4 [5, 7, 8, 10, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0323_leafM : List (List ℕ) :=
  [[], [], [5], [593], [], [], [5536]]

/-- The masks are those of the entries. -/
theorem base3_0323_leafM_ok : base3_0323_leafM = base3_0323_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0323_plainE : base3_0323.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0323_inj : Function.Injective base3_0323.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0323_ok : Leaf.okPart base3_0323 [] base3_0323_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0323_chunk0 : Leaf.unkPartM base3_0323_leaf base3_0323_leafM (List.take 32 base3_0323_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0323_chunk1 : Leaf.unkPartM base3_0323_leaf base3_0323_leafM (List.take 32 (List.drop 32 base3_0323_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0323_chunk2 : Leaf.unkPartM base3_0323_leaf base3_0323_leafM (List.take 32 (List.drop 64 base3_0323_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_0323_chunk3 : Leaf.unkPartM base3_0323_leaf base3_0323_leafM (List.take 32 (List.drop 96 base3_0323_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0323_rest : Leaf.restPart base3_0323 base3_0323_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0323_checked : Leaf.check base3_0323 [] base3_0323_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0323) (ok := base3_0323_leaf) (chunks := [(List.take 32 base3_0323_U), (List.take 32 (List.drop 32 base3_0323_U)), (List.take 32 (List.drop 64 base3_0323_U)), (List.take 32 (List.drop 96 base3_0323_U))]) base3_0323_ok rfl ?_ base3_0323_leafM_ok ?_ base3_0323_rest
  · rw [base3_0323_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0323_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0323_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0323_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0323_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 324. A private group that is empty is not listed. -/
def base3_0324 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {1, 4}, {2, 4}, {3, 5}, {4, 5}, {0, 1, 2}, {0, 3, 4}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 2, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0324_nz : NeZero base3_0324.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0324_U : List (Fin base3_0324.n × Fin base3_0324.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (7 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (1 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (6 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (6 : Fin 13))]

theorem base3_0324_unknowns : base3_0324.unknownList = base3_0324_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0324_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 4 6), 1), (.pos (.floor (∅ : Finset (Fin 6)) [0]), 1),
    (.pos (.floor {3, 5} [0, 4, 6, 9]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1), (.pos (.sees 0 4 [5, 7, 8, 10, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0324_leafM : List (List ℕ) :=
  [[], [], [1], [593], [], [], [], [5536]]

/-- The masks are those of the entries. -/
theorem base3_0324_leafM_ok : base3_0324_leafM = base3_0324_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0324_plainE : base3_0324.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0324_inj : Function.Injective base3_0324.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0324_ok : Leaf.okPart base3_0324 [] base3_0324_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0324_chunk0 : Leaf.unkPartM base3_0324_leaf base3_0324_leafM (List.take 32 base3_0324_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0324_chunk1 : Leaf.unkPartM base3_0324_leaf base3_0324_leafM (List.take 32 (List.drop 32 base3_0324_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0324_chunk2 : Leaf.unkPartM base3_0324_leaf base3_0324_leafM (List.take 32 (List.drop 64 base3_0324_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_0324_chunk3 : Leaf.unkPartM base3_0324_leaf base3_0324_leafM (List.take 32 (List.drop 96 base3_0324_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0324_rest : Leaf.restPart base3_0324 base3_0324_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0324_checked : Leaf.check base3_0324 [] base3_0324_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0324) (ok := base3_0324_leaf) (chunks := [(List.take 32 base3_0324_U), (List.take 32 (List.drop 32 base3_0324_U)), (List.take 32 (List.drop 64 base3_0324_U)), (List.take 32 (List.drop 96 base3_0324_U))]) base3_0324_ok rfl ?_ base3_0324_leafM_ok ?_ base3_0324_rest
  · rw [base3_0324_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0324_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0324_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0324_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0324_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 325. A private group that is empty is not listed. -/
def base3_0325 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {1, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 2}, {0, 3, 4}],
   [7, 4, 4, 4, 3, 2, 2, 1, 2, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0325_nz : NeZero base3_0325.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0325_U : List (Fin base3_0325.n × Fin base3_0325.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (7 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (1 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base3_0325_unknowns : base3_0325.unknownList = base3_0325_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0325_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 6), 1), (.pos (.floor {2, 5} [0, 3, 6, 8]), 1),
    (.pos (.floor {3, 5} [0, 4, 6, 10]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.pair 1 6 (none : Option (Fin 14))), 1), (.pos (.pair 2 6 (none : Option (Fin 14))), 1), (.pos (.sees 0 4 [5, 7, 9, 11, 13]), 1),
    (.pos (.sees 6 4 [5, 7, 9, 11, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0325_leafM : List (List ℕ) :=
  [[], [], [329], [1105], [], [], [], [], [10912], [10912]]

/-- The masks are those of the entries. -/
theorem base3_0325_leafM_ok : base3_0325_leafM = base3_0325_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0325_plainE : base3_0325.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0325_inj : Function.Injective base3_0325.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0325_ok : Leaf.okPart base3_0325 [] base3_0325_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0325_chunk0 : Leaf.unkPartM base3_0325_leaf base3_0325_leafM (List.take 32 base3_0325_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0325_chunk1 : Leaf.unkPartM base3_0325_leaf base3_0325_leafM (List.take 32 (List.drop 32 base3_0325_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0325_chunk2 : Leaf.unkPartM base3_0325_leaf base3_0325_leafM (List.take 32 (List.drop 64 base3_0325_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_0325_chunk3 : Leaf.unkPartM base3_0325_leaf base3_0325_leafM (List.take 32 (List.drop 96 base3_0325_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0325_rest : Leaf.restPart base3_0325 base3_0325_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0325_checked : Leaf.check base3_0325 [] base3_0325_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0325) (ok := base3_0325_leaf) (chunks := [(List.take 32 base3_0325_U), (List.take 32 (List.drop 32 base3_0325_U)), (List.take 32 (List.drop 64 base3_0325_U)), (List.take 32 (List.drop 96 base3_0325_U))]) base3_0325_ok rfl ?_ base3_0325_leafM_ok ?_ base3_0325_rest
  · rw [base3_0325_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0325_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0325_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0325_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0325_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 326. A private group that is empty is not listed. -/
def base3_0326 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {1, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 2}, {0, 3, 4}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 2, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0326_nz : NeZero base3_0326.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0326_U : List (Fin base3_0326.n × Fin base3_0326.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (7 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (1 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base3_0326_unknowns : base3_0326.unknownList = base3_0326_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0326_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 6), 2), (.pos (.floor {2, 5} [0, 3, 6, 8]), 2),
    (.pos (.floor {3, 5} [0, 4, 6, 10]), 2), (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 2),
    (.pos (.pair 1 6 (none : Option (Fin 14))), 1), (.pos (.pair 2 6 (none : Option (Fin 14))), 1), (.pos (.pair 5 6 (some 11 : Option (Fin 14))), 1),
    (.pos (.sees 0 4 [5, 7, 9, 11, 13]), 2), (.pos (.sees 6 0 [1, 12, 13]), 1), (.pos (.sees 6 1 [2, 7, 12]), 1),
    (.pos (.sees 6 4 [5, 7, 9, 11, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0326_leafM : List (List ℕ) :=
  [[], [], [329], [1105], [], [], [], [], [], [10912], [12290], [4228], [10912]]

/-- The masks are those of the entries. -/
theorem base3_0326_leafM_ok : base3_0326_leafM = base3_0326_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0326_plainE : base3_0326.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0326_inj : Function.Injective base3_0326.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0326_ok : Leaf.okPart base3_0326 [] base3_0326_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0326_chunk0 : Leaf.unkPartM base3_0326_leaf base3_0326_leafM (List.take 32 base3_0326_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0326_chunk1 : Leaf.unkPartM base3_0326_leaf base3_0326_leafM (List.take 32 (List.drop 32 base3_0326_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0326_chunk2 : Leaf.unkPartM base3_0326_leaf base3_0326_leafM (List.take 32 (List.drop 64 base3_0326_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_0326_chunk3 : Leaf.unkPartM base3_0326_leaf base3_0326_leafM (List.take 32 (List.drop 96 base3_0326_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0326_rest : Leaf.restPart base3_0326 base3_0326_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0326_checked : Leaf.check base3_0326 [] base3_0326_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0326) (ok := base3_0326_leaf) (chunks := [(List.take 32 base3_0326_U), (List.take 32 (List.drop 32 base3_0326_U)), (List.take 32 (List.drop 64 base3_0326_U)), (List.take 32 (List.drop 96 base3_0326_U))]) base3_0326_ok rfl ?_ base3_0326_leafM_ok ?_ base3_0326_rest
  · rw [base3_0326_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0326_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0326_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0326_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0326_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 327. A private group that is empty is not listed. -/
def base3_0327 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {1, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 2}, {0, 3, 4}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0327_nz : NeZero base3_0327.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0327_U : List (Fin base3_0327.n × Fin base3_0327.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (7 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (1 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base3_0327_unknowns : base3_0327.unknownList = base3_0327_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0327_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 14), (.pos (.cap 1), 3), (.pos (.cap 2), 3),
    (.pos (.cap 3), 3), (.pos (.cap 4), 3), (.pos (.cap 5), 3),
    (.pos (.cap 6), 3), (.pos (.floor {1, 3} [0, 2, 4]), 1), (.pos (.floor {1, 4} [0, 2, 5, 7]), 3),
    (.pos (.floor {2, 3} [0, 3, 4]), 3), (.pos (.floor {2, 5} [0, 3, 6, 8]), 3), (.pos (.floor {4, 5} [0, 5, 6, 11]), 3),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 12]), 6), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 7, 9]), 3), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 8, 10]), 3),
    (.pos (.floor {0, 3, 4, 5} [0, 1, 4, 5, 6, 9, 10, 11, 13]), 3), (.pos (.contact 0 1), 8), (.pos (.contact 0 2), 4),
    (.pos (.contact 0 3), 2), (.pos (.contact 0 5), 1), (.pos (.contact 0 6), 1),
    (.pos (.pair 1 6 (none : Option (Fin 14))), 3), (.pos (.pair 2 4 (none : Option (Fin 14))), 2), (.pos (.pair 3 5 (none : Option (Fin 14))), 3),
    (.pos (.sees 0 3 [4, 9, 10, 13]), 4), (.pos (.sees 0 4 [5, 7, 9, 11, 13]), 4), (.pos (.sees 0 5 [6, 8, 10, 11]), 4),
    (.pos (.sees 2 5 [6, 8, 10, 11]), 3), (.pos (.sees 3 4 [5, 7, 9, 11, 13]), 3), (.pos (.sees 4 0 [1, 12, 13]), 3),
    (.pos (.sees 5 0 [1, 12, 13]), 3), (.pos (.sees 6 1 [2, 7, 12]), 3), (.pos (.sees 7 0 [1, 12, 13]), 3),
    (.pos (.sees 13 1 [2, 7, 12]), 3)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0327_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [21], [165], [25], [329], [2145], [4111], [693], [1369], [11891], [], [], [], [], [], [], [], [], [9744], [10912], [3392], [3392], [10912], [12290], [12290], [4228], [12290], [4228]]

/-- The masks are those of the entries. -/
theorem base3_0327_leafM_ok : base3_0327_leafM = base3_0327_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0327_plainE : base3_0327.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0327_inj : Function.Injective base3_0327.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0327_ok : Leaf.okPart base3_0327 [] base3_0327_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0327_chunk0 : Leaf.unkPartM base3_0327_leaf base3_0327_leafM (List.take 32 base3_0327_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0327_chunk1 : Leaf.unkPartM base3_0327_leaf base3_0327_leafM (List.take 32 (List.drop 32 base3_0327_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0327_chunk2 : Leaf.unkPartM base3_0327_leaf base3_0327_leafM (List.take 32 (List.drop 64 base3_0327_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_0327_chunk3 : Leaf.unkPartM base3_0327_leaf base3_0327_leafM (List.take 32 (List.drop 96 base3_0327_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0327_rest : Leaf.restPart base3_0327 base3_0327_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0327_checked : Leaf.check base3_0327 [] base3_0327_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0327) (ok := base3_0327_leaf) (chunks := [(List.take 32 base3_0327_U), (List.take 32 (List.drop 32 base3_0327_U)), (List.take 32 (List.drop 64 base3_0327_U)), (List.take 32 (List.drop 96 base3_0327_U))]) base3_0327_ok rfl ?_ base3_0327_leafM_ok ?_ base3_0327_rest
  · rw [base3_0327_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0327_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0327_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0327_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0327_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 328. A private group that is empty is not listed. -/
def base3_0328 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {1, 4}, {2, 5}, {3, 5}, {4, 5}, {0, 1, 2}, {0, 3, 4}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 2, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0328_nz : NeZero base3_0328.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0328_U : List (Fin base3_0328.n × Fin base3_0328.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (7 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (1 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (6 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (6 : Fin 13)), ((12 : Fin 13), (8 : Fin 13))]

theorem base3_0328_unknowns : base3_0328.unknownList = base3_0328_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0328_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 6), 2), (.pos (.floor {2, 5} [0, 3, 6, 8]), 2),
    (.pos (.floor {3, 5} [0, 4, 6, 9]), 2), (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 2),
    (.pos (.pair 1 6 (none : Option (Fin 13))), 1), (.pos (.pair 2 6 (none : Option (Fin 13))), 1), (.pos (.sees 0 4 [5, 7, 10, 12]), 2),
    (.pos (.sees 6 0 [1, 11, 12]), 1), (.pos (.sees 6 1 [2, 7, 11]), 1), (.pos (.sees 6 4 [5, 7, 10, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0328_leafM : List (List ℕ) :=
  [[], [], [329], [593], [], [], [], [], [5280], [6146], [2180], [5280]]

/-- The masks are those of the entries. -/
theorem base3_0328_leafM_ok : base3_0328_leafM = base3_0328_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0328_plainE : base3_0328.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0328_inj : Function.Injective base3_0328.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0328_ok : Leaf.okPart base3_0328 [] base3_0328_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0328_chunk0 : Leaf.unkPartM base3_0328_leaf base3_0328_leafM (List.take 32 base3_0328_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0328_chunk1 : Leaf.unkPartM base3_0328_leaf base3_0328_leafM (List.take 32 (List.drop 32 base3_0328_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0328_chunk2 : Leaf.unkPartM base3_0328_leaf base3_0328_leafM (List.take 32 (List.drop 64 base3_0328_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_0328_chunk3 : Leaf.unkPartM base3_0328_leaf base3_0328_leafM (List.take 32 (List.drop 96 base3_0328_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0328_rest : Leaf.restPart base3_0328 base3_0328_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0328_checked : Leaf.check base3_0328 [] base3_0328_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0328) (ok := base3_0328_leaf) (chunks := [(List.take 32 base3_0328_U), (List.take 32 (List.drop 32 base3_0328_U)), (List.take 32 (List.drop 64 base3_0328_U)), (List.take 32 (List.drop 96 base3_0328_U))]) base3_0328_ok rfl ?_ base3_0328_leafM_ok ?_ base3_0328_rest
  · rw [base3_0328_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0328_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0328_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0328_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0328_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 329. A private group that is empty is not listed. -/
def base3_0329 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {1, 5}, {2, 5}, {3, 4}, {4, 5}, {0, 1, 2}, {0, 3, 4}],
   [7, 4, 4, 4, 3, 2, 2, 2, 1, 2, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0329_nz : NeZero base3_0329.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0329_U : List (Fin base3_0329.n × Fin base3_0329.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (7 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (1 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (6 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (6 : Fin 13)), ((12 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (8 : Fin 13))]

theorem base3_0329_unknowns : base3_0329.unknownList = base3_0329_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0329_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 11]), 1), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 7, 8]), 1), (.pos (.contact 0 4), 1),
    (.pos (.pair 2 4 (none : Option (Fin 13))), 1), (.pos (.pair 3 4 (none : Option (Fin 13))), 1), (.pos (.sees 0 4 [5, 9, 10, 12]), 1),
    (.pos (.sees 2 4 [5, 9, 10, 12]), 1), (.pos (.sees 3 4 [5, 9, 10, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0329_leafM : List (List ℕ) :=
  [[], [], [], [2063], [461], [], [], [], [5664], [5664], [5664]]

/-- The masks are those of the entries. -/
theorem base3_0329_leafM_ok : base3_0329_leafM = base3_0329_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0329_plainE : base3_0329.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0329_inj : Function.Injective base3_0329.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0329_ok : Leaf.okPart base3_0329 [] base3_0329_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0329_chunk0 : Leaf.unkPartM base3_0329_leaf base3_0329_leafM (List.take 32 base3_0329_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0329_chunk1 : Leaf.unkPartM base3_0329_leaf base3_0329_leafM (List.take 32 (List.drop 32 base3_0329_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0329_chunk2 : Leaf.unkPartM base3_0329_leaf base3_0329_leafM (List.take 32 (List.drop 64 base3_0329_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_0329_chunk3 : Leaf.unkPartM base3_0329_leaf base3_0329_leafM (List.take 32 (List.drop 96 base3_0329_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0329_rest : Leaf.restPart base3_0329 base3_0329_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0329_checked : Leaf.check base3_0329 [] base3_0329_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0329) (ok := base3_0329_leaf) (chunks := [(List.take 32 base3_0329_U), (List.take 32 (List.drop 32 base3_0329_U)), (List.take 32 (List.drop 64 base3_0329_U)), (List.take 32 (List.drop 96 base3_0329_U))]) base3_0329_ok rfl ?_ base3_0329_leafM_ok ?_ base3_0329_rest
  · rw [base3_0329_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0329_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0329_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0329_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0329_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 330. A private group that is empty is not listed. -/
def base3_0330 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {1, 5}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 2}, {0, 3, 4}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 2, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0330_nz : NeZero base3_0330.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0330_U : List (Fin base3_0330.n × Fin base3_0330.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (7 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (1 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base3_0330_unknowns : base3_0330.unknownList = base3_0330_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0330_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 4 5), 1), (.pos (.floor {0} [0, 1]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 9]), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.sees 0 5 [6, 7, 8, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0330_leafM : List (List ℕ) :=
  [[], [], [3], [561], [], [], [3520]]

/-- The masks are those of the entries. -/
theorem base3_0330_leafM_ok : base3_0330_leafM = base3_0330_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0330_plainE : base3_0330.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0330_inj : Function.Injective base3_0330.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0330_ok : Leaf.okPart base3_0330 [] base3_0330_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0330_chunk0 : Leaf.unkPartM base3_0330_leaf base3_0330_leafM (List.take 32 base3_0330_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0330_chunk1 : Leaf.unkPartM base3_0330_leaf base3_0330_leafM (List.take 32 (List.drop 32 base3_0330_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0330_chunk2 : Leaf.unkPartM base3_0330_leaf base3_0330_leafM (List.take 32 (List.drop 64 base3_0330_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_0330_chunk3 : Leaf.unkPartM base3_0330_leaf base3_0330_leafM (List.take 32 (List.drop 96 base3_0330_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0330_rest : Leaf.restPart base3_0330 base3_0330_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0330_checked : Leaf.check base3_0330 [] base3_0330_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0330) (ok := base3_0330_leaf) (chunks := [(List.take 32 base3_0330_U), (List.take 32 (List.drop 32 base3_0330_U)), (List.take 32 (List.drop 64 base3_0330_U)), (List.take 32 (List.drop 96 base3_0330_U))]) base3_0330_ok rfl ?_ base3_0330_leafM_ok ?_ base3_0330_rest
  · rw [base3_0330_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0330_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0330_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0330_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0330_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 331. A private group that is empty is not listed. -/
def base3_0331 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {1, 5}, {2, 5}, {3, 4}, {4, 5}, {0, 1, 2}, {0, 3, 4}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 2, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0331_nz : NeZero base3_0331.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0331_U : List (Fin base3_0331.n × Fin base3_0331.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (7 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (1 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (6 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (6 : Fin 13)), ((12 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (8 : Fin 13))]

theorem base3_0331_unknowns : base3_0331.unknownList = base3_0331_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0331_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 4 5), 1), (.pos (.floor (∅ : Finset (Fin 6)) [0]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 9]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1), (.pos (.sees 0 5 [6, 7, 8, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0331_leafM : List (List ℕ) :=
  [[], [], [1], [561], [], [], [], [1472]]

/-- The masks are those of the entries. -/
theorem base3_0331_leafM_ok : base3_0331_leafM = base3_0331_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0331_plainE : base3_0331.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0331_inj : Function.Injective base3_0331.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0331_ok : Leaf.okPart base3_0331 [] base3_0331_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0331_chunk0 : Leaf.unkPartM base3_0331_leaf base3_0331_leafM (List.take 32 base3_0331_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0331_chunk1 : Leaf.unkPartM base3_0331_leaf base3_0331_leafM (List.take 32 (List.drop 32 base3_0331_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0331_chunk2 : Leaf.unkPartM base3_0331_leaf base3_0331_leafM (List.take 32 (List.drop 64 base3_0331_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_0331_chunk3 : Leaf.unkPartM base3_0331_leaf base3_0331_leafM (List.take 32 (List.drop 96 base3_0331_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0331_rest : Leaf.restPart base3_0331 base3_0331_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0331_checked : Leaf.check base3_0331 [] base3_0331_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0331) (ok := base3_0331_leaf) (chunks := [(List.take 32 base3_0331_U), (List.take 32 (List.drop 32 base3_0331_U)), (List.take 32 (List.drop 64 base3_0331_U)), (List.take 32 (List.drop 96 base3_0331_U))]) base3_0331_ok rfl ?_ base3_0331_leafM_ok ?_ base3_0331_rest
  · rw [base3_0331_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0331_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0331_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0331_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0331_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 332. A private group that is empty is not listed. -/
def base3_0332 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {1, 5}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 2}, {0, 3, 4}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0332_nz : NeZero base3_0332.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0332_U : List (Fin base3_0332.n × Fin base3_0332.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (7 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (1 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base3_0332_unknowns : base3_0332.unknownList = base3_0332_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0332_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 6), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {1, 5} [0, 2, 6, 7]), 1), (.pos (.floor {2, 5} [0, 3, 6, 8]), 1),
    (.pos (.floor {3, 5} [0, 4, 6, 10]), 1), (.pos (.floor {4, 5} [0, 5, 6, 11]), 1), (.pos (.contact 0 1), 3),
    (.pos (.contact 0 2), 2), (.pos (.contact 0 3), 1), (.pos (.sees 0 3 [4, 9, 10, 13]), 1),
    (.pos (.sees 0 4 [5, 9, 11, 13]), 2), (.pos (.sees 6 0 [1, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0332_leafM : List (List ℕ) :=
  [[], [], [9], [17], [197], [329], [1105], [2145], [], [], [], [9744], [10784], [12290]]

/-- The masks are those of the entries. -/
theorem base3_0332_leafM_ok : base3_0332_leafM = base3_0332_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0332_plainE : base3_0332.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0332_inj : Function.Injective base3_0332.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0332_ok : Leaf.okPart base3_0332 [] base3_0332_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0332_chunk0 : Leaf.unkPartM base3_0332_leaf base3_0332_leafM (List.take 32 base3_0332_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0332_chunk1 : Leaf.unkPartM base3_0332_leaf base3_0332_leafM (List.take 32 (List.drop 32 base3_0332_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0332_chunk2 : Leaf.unkPartM base3_0332_leaf base3_0332_leafM (List.take 32 (List.drop 64 base3_0332_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_0332_chunk3 : Leaf.unkPartM base3_0332_leaf base3_0332_leafM (List.take 32 (List.drop 96 base3_0332_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0332_rest : Leaf.restPart base3_0332 base3_0332_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0332_checked : Leaf.check base3_0332 [] base3_0332_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0332) (ok := base3_0332_leaf) (chunks := [(List.take 32 base3_0332_U), (List.take 32 (List.drop 32 base3_0332_U)), (List.take 32 (List.drop 64 base3_0332_U)), (List.take 32 (List.drop 96 base3_0332_U))]) base3_0332_ok rfl ?_ base3_0332_leafM_ok ?_ base3_0332_rest
  · rw [base3_0332_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0332_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0332_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0332_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0332_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 333. A private group that is empty is not listed. -/
def base3_0333 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 5}, {3, 5}, {4, 5}, {0, 1, 2}, {0, 3, 4}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 2, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0333_nz : NeZero base3_0333.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0333_U : List (Fin base3_0333.n × Fin base3_0333.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (6 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (6 : Fin 13)), ((12 : Fin 13), (8 : Fin 13))]

theorem base3_0333_unknowns : base3_0333.unknownList = base3_0333_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0333_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 11]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.sees 0 5 [6, 8, 9, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0333_leafM : List (List ℕ) :=
  [[], [17], [33], [], [], [], [], [], [], [1856]]

/-- The masks are those of the entries. -/
theorem base3_0333_leafM_ok : base3_0333_leafM = base3_0333_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0333_plainE : base3_0333.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0333_inj : Function.Injective base3_0333.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0333_ok : Leaf.okPart base3_0333 [] base3_0333_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0333_chunk0 : Leaf.unkPartM base3_0333_leaf base3_0333_leafM (List.take 32 base3_0333_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0333_chunk1 : Leaf.unkPartM base3_0333_leaf base3_0333_leafM (List.take 32 (List.drop 32 base3_0333_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0333_chunk2 : Leaf.unkPartM base3_0333_leaf base3_0333_leafM (List.take 32 (List.drop 64 base3_0333_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_0333_chunk3 : Leaf.unkPartM base3_0333_leaf base3_0333_leafM (List.take 32 (List.drop 96 base3_0333_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0333_rest : Leaf.restPart base3_0333 base3_0333_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0333_checked : Leaf.check base3_0333 [] base3_0333_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0333) (ok := base3_0333_leaf) (chunks := [(List.take 32 base3_0333_U), (List.take 32 (List.drop 32 base3_0333_U)), (List.take 32 (List.drop 64 base3_0333_U)), (List.take 32 (List.drop 96 base3_0333_U))]) base3_0333_ok rfl ?_ base3_0333_leafM_ok ?_ base3_0333_rest
  · rw [base3_0333_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0333_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0333_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0333_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0333_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 334. A private group that is empty is not listed. -/
def base3_0334 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 5}, {3, 5}, {4, 5}, {0, 1, 2}, {2, 3, 4}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 2, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0334_nz : NeZero base3_0334.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0334_U : List (Fin base3_0334.n × Fin base3_0334.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (6 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (6 : Fin 13)), ((12 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (8 : Fin 13))]

theorem base3_0334_unknowns : base3_0334.unknownList = base3_0334_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0334_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 11]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.sees 0 5 [6, 8, 9, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0334_leafM : List (List ℕ) :=
  [[], [17], [33], [], [], [], [], [], [], [1856]]

/-- The masks are those of the entries. -/
theorem base3_0334_leafM_ok : base3_0334_leafM = base3_0334_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0334_plainE : base3_0334.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0334_inj : Function.Injective base3_0334.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0334_ok : Leaf.okPart base3_0334 [] base3_0334_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0334_chunk0 : Leaf.unkPartM base3_0334_leaf base3_0334_leafM (List.take 32 base3_0334_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0334_chunk1 : Leaf.unkPartM base3_0334_leaf base3_0334_leafM (List.take 32 (List.drop 32 base3_0334_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0334_chunk2 : Leaf.unkPartM base3_0334_leaf base3_0334_leafM (List.take 32 (List.drop 64 base3_0334_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_0334_chunk3 : Leaf.unkPartM base3_0334_leaf base3_0334_leafM (List.take 32 (List.drop 96 base3_0334_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0334_rest : Leaf.restPart base3_0334 base3_0334_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0334_checked : Leaf.check base3_0334 [] base3_0334_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0334) (ok := base3_0334_leaf) (chunks := [(List.take 32 base3_0334_U), (List.take 32 (List.drop 32 base3_0334_U)), (List.take 32 (List.drop 64 base3_0334_U)), (List.take 32 (List.drop 96 base3_0334_U))]) base3_0334_ok rfl ?_ base3_0334_leafM_ok ?_ base3_0334_rest
  · rw [base3_0334_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0334_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0334_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0334_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0334_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 335. A private group that is empty is not listed. -/
def base3_0335 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 5}, {3, 5}, {4, 5}, {0, 1, 2}, {2, 3, 4}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 2, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0335_nz : NeZero base3_0335.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0335_U : List (Fin base3_0335.n × Fin base3_0335.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (6 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (6 : Fin 13)), ((12 : Fin 13), (7 : Fin 13))]

theorem base3_0335_unknowns : base3_0335.unknownList = base3_0335_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0335_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 11]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.sees 0 5 [6, 8, 9, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0335_leafM : List (List ℕ) :=
  [[], [17], [33], [], [], [], [], [], [], [1856]]

/-- The masks are those of the entries. -/
theorem base3_0335_leafM_ok : base3_0335_leafM = base3_0335_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0335_plainE : base3_0335.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0335_inj : Function.Injective base3_0335.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0335_ok : Leaf.okPart base3_0335 [] base3_0335_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0335_chunk0 : Leaf.unkPartM base3_0335_leaf base3_0335_leafM (List.take 32 base3_0335_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0335_chunk1 : Leaf.unkPartM base3_0335_leaf base3_0335_leafM (List.take 32 (List.drop 32 base3_0335_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0335_chunk2 : Leaf.unkPartM base3_0335_leaf base3_0335_leafM (List.take 32 (List.drop 64 base3_0335_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_0335_chunk3 : Leaf.unkPartM base3_0335_leaf base3_0335_leafM (List.take 32 (List.drop 96 base3_0335_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0335_rest : Leaf.restPart base3_0335 base3_0335_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0335_checked : Leaf.check base3_0335 [] base3_0335_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0335) (ok := base3_0335_leaf) (chunks := [(List.take 32 base3_0335_U), (List.take 32 (List.drop 32 base3_0335_U)), (List.take 32 (List.drop 64 base3_0335_U)), (List.take 32 (List.drop 96 base3_0335_U))]) base3_0335_ok rfl ?_ base3_0335_leafM_ok ?_ base3_0335_rest
  · rw [base3_0335_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0335_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0335_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0335_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0335_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 336. A private group that is empty is not listed. -/
def base3_0336 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {3, 5}, {4, 5}, {0, 1, 2}, {2, 3, 4}],
   [7, 4, 4, 4, 3, 3, 1, 1, 3, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0336_nz : NeZero base3_0336.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0336_U : List (Fin base3_0336.n × Fin base3_0336.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (11 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (8 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (11 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (8 : Fin 12)), ((3 : Fin 12), (9 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (9 : Fin 12)), ((4 : Fin 12), (10 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (10 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (10 : Fin 12)), ((6 : Fin 12), (11 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (11 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (2 : Fin 12)), ((8 : Fin 12), (3 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (7 : Fin 12)), ((8 : Fin 12), (10 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (3 : Fin 12)), ((9 : Fin 12), (4 : Fin 12)), ((9 : Fin 12), (7 : Fin 12)), ((9 : Fin 12), (10 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (4 : Fin 12)), ((10 : Fin 12), (5 : Fin 12)), ((10 : Fin 12), (6 : Fin 12)), ((10 : Fin 12), (8 : Fin 12)), ((10 : Fin 12), (9 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (1 : Fin 12)), ((11 : Fin 12), (2 : Fin 12)), ((11 : Fin 12), (6 : Fin 12)), ((11 : Fin 12), (7 : Fin 12))]

theorem base3_0336_unknowns : base3_0336.unknownList = base3_0336_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0336_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 6), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1),
    (.pos (.floor {3, 5} [0, 4, 6, 8]), 1), (.pos (.floor {4, 5} [0, 5, 6, 9]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 10]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.pair 1 6 (none : Option (Fin 12))), 1), (.pos (.sees 6 1 [2, 7, 10]), 1),
    (.pos (.sees 11 5 [6, 8, 9]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0336_leafM : List (List ℕ) :=
  [[], [], [], [337], [609], [], [], [], [], [], [], [1156], [832]]

/-- The masks are those of the entries. -/
theorem base3_0336_leafM_ok : base3_0336_leafM = base3_0336_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0336_plainE : base3_0336.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0336_inj : Function.Injective base3_0336.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0336_ok : Leaf.okPart base3_0336 [] base3_0336_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0336_chunk0 : Leaf.unkPartM base3_0336_leaf base3_0336_leafM (List.take 32 base3_0336_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0336_chunk1 : Leaf.unkPartM base3_0336_leaf base3_0336_leafM (List.take 32 (List.drop 32 base3_0336_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0336_chunk2 : Leaf.unkPartM base3_0336_leaf base3_0336_leafM (List.take 32 (List.drop 64 base3_0336_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_0336_chunk3 : Leaf.unkPartM base3_0336_leaf base3_0336_leafM (List.take 32 (List.drop 96 base3_0336_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0336_rest : Leaf.restPart base3_0336 base3_0336_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0336_checked : Leaf.check base3_0336 [] base3_0336_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0336) (ok := base3_0336_leaf) (chunks := [(List.take 32 base3_0336_U), (List.take 32 (List.drop 32 base3_0336_U)), (List.take 32 (List.drop 64 base3_0336_U)), (List.take 32 (List.drop 96 base3_0336_U))]) base3_0336_ok rfl ?_ base3_0336_leafM_ok ?_ base3_0336_rest
  · rw [base3_0336_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0336_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0336_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0336_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0336_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 337. A private group that is empty is not listed. -/
def base3_0337 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 5}, {2, 5}, {3, 5}, {4, 5}, {0, 1, 2}, {0, 3, 4}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0337_nz : NeZero base3_0337.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0337_U : List (Fin base3_0337.n × Fin base3_0337.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base3_0337_unknowns : base3_0337.unknownList = base3_0337_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0337_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 7 1 4), 1), (.pos (.sees 0 5 [6, 8, 9, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0337_leafM : List (List ℕ) :=
  [[], [17], [33], [], [], [], [], [3904]]

/-- The masks are those of the entries. -/
theorem base3_0337_leafM_ok : base3_0337_leafM = base3_0337_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0337_plainE : base3_0337.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0337_inj : Function.Injective base3_0337.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0337_ok : Leaf.okPart base3_0337 [] base3_0337_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0337_chunk0 : Leaf.unkPartM base3_0337_leaf base3_0337_leafM (List.take 32 base3_0337_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0337_chunk1 : Leaf.unkPartM base3_0337_leaf base3_0337_leafM (List.take 32 (List.drop 32 base3_0337_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0337_chunk2 : Leaf.unkPartM base3_0337_leaf base3_0337_leafM (List.take 32 (List.drop 64 base3_0337_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_0337_chunk3 : Leaf.unkPartM base3_0337_leaf base3_0337_leafM (List.take 32 (List.drop 96 base3_0337_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0337_rest : Leaf.restPart base3_0337 base3_0337_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0337_checked : Leaf.check base3_0337 [] base3_0337_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0337) (ok := base3_0337_leaf) (chunks := [(List.take 32 base3_0337_U), (List.take 32 (List.drop 32 base3_0337_U)), (List.take 32 (List.drop 64 base3_0337_U)), (List.take 32 (List.drop 96 base3_0337_U))]) base3_0337_ok rfl ?_ base3_0337_leafM_ok ?_ base3_0337_rest
  · rw [base3_0337_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0337_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0337_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0337_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0337_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 338. A private group that is empty is not listed. -/
def base3_0338 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 5}, {2, 5}, {3, 5}, {4, 5}, {0, 1, 2}, {1, 3, 4}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0338_nz : NeZero base3_0338.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0338_U : List (Fin base3_0338.n × Fin base3_0338.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base3_0338_unknowns : base3_0338.unknownList = base3_0338_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0338_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 7 1 4), 1), (.pos (.sees 0 5 [6, 8, 9, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0338_leafM : List (List ℕ) :=
  [[], [17], [33], [], [], [], [], [3904]]

/-- The masks are those of the entries. -/
theorem base3_0338_leafM_ok : base3_0338_leafM = base3_0338_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0338_plainE : base3_0338.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0338_inj : Function.Injective base3_0338.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0338_ok : Leaf.okPart base3_0338 [] base3_0338_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0338_chunk0 : Leaf.unkPartM base3_0338_leaf base3_0338_leafM (List.take 32 base3_0338_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0338_chunk1 : Leaf.unkPartM base3_0338_leaf base3_0338_leafM (List.take 32 (List.drop 32 base3_0338_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0338_chunk2 : Leaf.unkPartM base3_0338_leaf base3_0338_leafM (List.take 32 (List.drop 64 base3_0338_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_0338_chunk3 : Leaf.unkPartM base3_0338_leaf base3_0338_leafM (List.take 32 (List.drop 96 base3_0338_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0338_rest : Leaf.restPart base3_0338 base3_0338_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0338_checked : Leaf.check base3_0338 [] base3_0338_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0338) (ok := base3_0338_leaf) (chunks := [(List.take 32 base3_0338_U), (List.take 32 (List.drop 32 base3_0338_U)), (List.take 32 (List.drop 64 base3_0338_U)), (List.take 32 (List.drop 96 base3_0338_U))]) base3_0338_ok rfl ?_ base3_0338_leafM_ok ?_ base3_0338_rest
  · rw [base3_0338_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0338_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0338_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0338_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0338_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 339. A private group that is empty is not listed. -/
def base3_0339 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 5}, {2, 5}, {3, 5}, {4, 5}, {0, 1, 2}, {1, 3, 4}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_0339_nz : NeZero base3_0339.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_0339_U : List (Fin base3_0339.n × Fin base3_0339.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base3_0339_unknowns : base3_0339.unknownList = base3_0339_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_0339_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 7 1 4), 1), (.pos (.sees 0 5 [6, 8, 9, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_0339_leafM : List (List ℕ) :=
  [[], [17], [33], [], [], [], [], [3904]]

/-- The masks are those of the entries. -/
theorem base3_0339_leafM_ok : base3_0339_leafM = base3_0339_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_0339_plainE : base3_0339.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_0339_inj : Function.Injective base3_0339.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_0339_ok : Leaf.okPart base3_0339 [] base3_0339_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_0339_chunk0 : Leaf.unkPartM base3_0339_leaf base3_0339_leafM (List.take 32 base3_0339_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_0339_chunk1 : Leaf.unkPartM base3_0339_leaf base3_0339_leafM (List.take 32 (List.drop 32 base3_0339_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_0339_chunk2 : Leaf.unkPartM base3_0339_leaf base3_0339_leafM (List.take 32 (List.drop 64 base3_0339_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_0339_chunk3 : Leaf.unkPartM base3_0339_leaf base3_0339_leafM (List.take 32 (List.drop 96 base3_0339_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_0339_rest : Leaf.restPart base3_0339 base3_0339_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_0339_checked : Leaf.check base3_0339 [] base3_0339_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_0339) (ok := base3_0339_leaf) (chunks := [(List.take 32 base3_0339_U), (List.take 32 (List.drop 32 base3_0339_U)), (List.take 32 (List.drop 64 base3_0339_U)), (List.take 32 (List.drop 96 base3_0339_U))]) base3_0339_ok rfl ?_ base3_0339_leafM_ok ?_ base3_0339_rest
  · rw [base3_0339_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0339_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0339_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_0339_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_0339_chunk3

end Erdos151
