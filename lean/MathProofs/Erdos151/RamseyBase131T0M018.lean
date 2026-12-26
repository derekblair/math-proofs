import MathProofs.Erdos151.RamseyClassFast

/-! Representatives 360 to 379 of the count triple (8, 16, 36) at 131 edges.
Every representative is a configuration with one leaf whose certificate the kernel
checks in parts: the entries, the unknowns in chunks (by the values of their positions and
the bit masks of their lists), and the remaining conditions. The unknowns are listed once;
the chunks are cuts of that list. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
representative 360. A private group that is empty is not listed. -/
def base0_0360 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0360_nz : NeZero base0_0360.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0360_U : List (Fin base0_0360.n × Fin base0_0360.n) :=
  [((0 : Fin 16), (0 : Fin 16)), ((0 : Fin 16), (1 : Fin 16)), ((0 : Fin 16), (2 : Fin 16)), ((0 : Fin 16), (3 : Fin 16)), ((0 : Fin 16), (4 : Fin 16)), ((0 : Fin 16), (5 : Fin 16)), ((0 : Fin 16), (6 : Fin 16)), ((0 : Fin 16), (7 : Fin 16)), ((0 : Fin 16), (8 : Fin 16)), ((0 : Fin 16), (9 : Fin 16)), ((0 : Fin 16), (10 : Fin 16)), ((0 : Fin 16), (11 : Fin 16)), ((0 : Fin 16), (12 : Fin 16)), ((0 : Fin 16), (13 : Fin 16)), ((0 : Fin 16), (14 : Fin 16)), ((0 : Fin 16), (15 : Fin 16)), ((1 : Fin 16), (0 : Fin 16)), ((1 : Fin 16), (2 : Fin 16)), ((1 : Fin 16), (3 : Fin 16)), ((1 : Fin 16), (4 : Fin 16)), ((1 : Fin 16), (5 : Fin 16)), ((1 : Fin 16), (6 : Fin 16)), ((1 : Fin 16), (9 : Fin 16)), ((1 : Fin 16), (10 : Fin 16)), ((1 : Fin 16), (11 : Fin 16)), ((1 : Fin 16), (12 : Fin 16)), ((1 : Fin 16), (13 : Fin 16)), ((1 : Fin 16), (14 : Fin 16)), ((1 : Fin 16), (15 : Fin 16)), ((2 : Fin 16), (0 : Fin 16)), ((2 : Fin 16), (1 : Fin 16)), ((2 : Fin 16), (3 : Fin 16)), ((2 : Fin 16), (4 : Fin 16)), ((2 : Fin 16), (5 : Fin 16)), ((2 : Fin 16), (6 : Fin 16)), ((2 : Fin 16), (7 : Fin 16)), ((2 : Fin 16), (8 : Fin 16)), ((2 : Fin 16), (11 : Fin 16)), ((2 : Fin 16), (12 : Fin 16)), ((2 : Fin 16), (13 : Fin 16)), ((2 : Fin 16), (14 : Fin 16)), ((2 : Fin 16), (15 : Fin 16)), ((3 : Fin 16), (0 : Fin 16)), ((3 : Fin 16), (1 : Fin 16)), ((3 : Fin 16), (2 : Fin 16)), ((3 : Fin 16), (4 : Fin 16)), ((3 : Fin 16), (5 : Fin 16)), ((3 : Fin 16), (6 : Fin 16)), ((3 : Fin 16), (8 : Fin 16)), ((3 : Fin 16), (10 : Fin 16)), ((3 : Fin 16), (13 : Fin 16)), ((3 : Fin 16), (14 : Fin 16)), ((3 : Fin 16), (15 : Fin 16)), ((4 : Fin 16), (0 : Fin 16)), ((4 : Fin 16), (1 : Fin 16)), ((4 : Fin 16), (2 : Fin 16)), ((4 : Fin 16), (3 : Fin 16)), ((4 : Fin 16), (5 : Fin 16)), ((4 : Fin 16), (6 : Fin 16)), ((4 : Fin 16), (7 : Fin 16)), ((4 : Fin 16), (9 : Fin 16)), ((4 : Fin 16), (11 : Fin 16)), ((4 : Fin 16), (12 : Fin 16)), ((4 : Fin 16), (15 : Fin 16)), ((5 : Fin 16), (0 : Fin 16)), ((5 : Fin 16), (1 : Fin 16)), ((5 : Fin 16), (2 : Fin 16)), ((5 : Fin 16), (3 : Fin 16)), ((5 : Fin 16), (4 : Fin 16)), ((5 : Fin 16), (6 : Fin 16)), ((5 : Fin 16), (7 : Fin 16)), ((5 : Fin 16), (8 : Fin 16)), ((5 : Fin 16), (9 : Fin 16)), ((5 : Fin 16), (10 : Fin 16)), ((5 : Fin 16), (12 : Fin 16)), ((5 : Fin 16), (14 : Fin 16)), ((6 : Fin 16), (0 : Fin 16)), ((6 : Fin 16), (1 : Fin 16)), ((6 : Fin 16), (2 : Fin 16)), ((6 : Fin 16), (3 : Fin 16)), ((6 : Fin 16), (4 : Fin 16)), ((6 : Fin 16), (5 : Fin 16)), ((6 : Fin 16), (7 : Fin 16)), ((6 : Fin 16), (8 : Fin 16)), ((6 : Fin 16), (9 : Fin 16)), ((6 : Fin 16), (10 : Fin 16)), ((6 : Fin 16), (11 : Fin 16)), ((6 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (0 : Fin 16)), ((7 : Fin 16), (2 : Fin 16)), ((7 : Fin 16), (4 : Fin 16)), ((7 : Fin 16), (5 : Fin 16)), ((7 : Fin 16), (6 : Fin 16)), ((7 : Fin 16), (10 : Fin 16)), ((7 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (14 : Fin 16)), ((7 : Fin 16), (15 : Fin 16)), ((8 : Fin 16), (0 : Fin 16)), ((8 : Fin 16), (2 : Fin 16)), ((8 : Fin 16), (3 : Fin 16)), ((8 : Fin 16), (5 : Fin 16)), ((8 : Fin 16), (6 : Fin 16)), ((8 : Fin 16), (9 : Fin 16)), ((8 : Fin 16), (11 : Fin 16)), ((8 : Fin 16), (12 : Fin 16)), ((8 : Fin 16), (15 : Fin 16)), ((9 : Fin 16), (0 : Fin 16)), ((9 : Fin 16), (1 : Fin 16)), ((9 : Fin 16), (4 : Fin 16)), ((9 : Fin 16), (5 : Fin 16)), ((9 : Fin 16), (6 : Fin 16)), ((9 : Fin 16), (8 : Fin 16)), ((9 : Fin 16), (13 : Fin 16)), ((9 : Fin 16), (14 : Fin 16)), ((9 : Fin 16), (15 : Fin 16)), ((10 : Fin 16), (0 : Fin 16)), ((10 : Fin 16), (1 : Fin 16)), ((10 : Fin 16), (3 : Fin 16)), ((10 : Fin 16), (5 : Fin 16)), ((10 : Fin 16), (6 : Fin 16)), ((10 : Fin 16), (7 : Fin 16)), ((10 : Fin 16), (11 : Fin 16)), ((10 : Fin 16), (12 : Fin 16)), ((10 : Fin 16), (15 : Fin 16)), ((11 : Fin 16), (0 : Fin 16)), ((11 : Fin 16), (1 : Fin 16)), ((11 : Fin 16), (2 : Fin 16)), ((11 : Fin 16), (4 : Fin 16)), ((11 : Fin 16), (6 : Fin 16)), ((11 : Fin 16), (8 : Fin 16)), ((11 : Fin 16), (10 : Fin 16)), ((11 : Fin 16), (14 : Fin 16)), ((12 : Fin 16), (0 : Fin 16)), ((12 : Fin 16), (1 : Fin 16)), ((12 : Fin 16), (2 : Fin 16)), ((12 : Fin 16), (4 : Fin 16)), ((12 : Fin 16), (5 : Fin 16)), ((12 : Fin 16), (8 : Fin 16)), ((12 : Fin 16), (10 : Fin 16)), ((12 : Fin 16), (13 : Fin 16)), ((13 : Fin 16), (0 : Fin 16)), ((13 : Fin 16), (1 : Fin 16)), ((13 : Fin 16), (2 : Fin 16)), ((13 : Fin 16), (3 : Fin 16)), ((13 : Fin 16), (6 : Fin 16)), ((13 : Fin 16), (7 : Fin 16)), ((13 : Fin 16), (9 : Fin 16)), ((13 : Fin 16), (12 : Fin 16)), ((14 : Fin 16), (0 : Fin 16)), ((14 : Fin 16), (1 : Fin 16)), ((14 : Fin 16), (2 : Fin 16)), ((14 : Fin 16), (3 : Fin 16)), ((14 : Fin 16), (5 : Fin 16)), ((14 : Fin 16), (7 : Fin 16)), ((14 : Fin 16), (9 : Fin 16)), ((14 : Fin 16), (11 : Fin 16)), ((15 : Fin 16), (0 : Fin 16)), ((15 : Fin 16), (1 : Fin 16)), ((15 : Fin 16), (2 : Fin 16)), ((15 : Fin 16), (3 : Fin 16)), ((15 : Fin 16), (4 : Fin 16)), ((15 : Fin 16), (7 : Fin 16)), ((15 : Fin 16), (8 : Fin 16)), ((15 : Fin 16), (9 : Fin 16)), ((15 : Fin 16), (10 : Fin 16))]

theorem base0_0360_unknowns : base0_0360.unknownList = base0_0360_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0360_leaf : List (Row 16 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 5 6), 1), (.pos (.floor (∅ : Finset (Fin 6)) [0]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 1), (.pos (.floor {4, 5} [0, 5, 6, 15]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.sees 0 2 [3, 7, 9, 11, 12]), 1), (.pos (.sees 0 3 [4, 8, 10, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0360_leafM : List (List ℕ) :=
  [[], [], [1], [], [32865], [], [], [6792], [25872]]

/-- The masks are those of the entries. -/
theorem base0_0360_leafM_ok : base0_0360_leafM = base0_0360_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0360_plainE : base0_0360.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0360_inj : Function.Injective base0_0360.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0360_ok : Leaf.okPart base0_0360 [] base0_0360_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0360_chunk0 : Leaf.unkPartM base0_0360_leaf base0_0360_leafM (List.take 32 base0_0360_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0360_chunk1 : Leaf.unkPartM base0_0360_leaf base0_0360_leafM (List.take 32 (List.drop 32 base0_0360_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0360_chunk2 : Leaf.unkPartM base0_0360_leaf base0_0360_leafM (List.take 32 (List.drop 64 base0_0360_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0360_chunk3 : Leaf.unkPartM base0_0360_leaf base0_0360_leafM (List.take 32 (List.drop 96 base0_0360_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0360_chunk4 : Leaf.unkPartM base0_0360_leaf base0_0360_leafM (List.take 32 (List.drop 128 base0_0360_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 5. -/
theorem base0_0360_chunk5 : Leaf.unkPartM base0_0360_leaf base0_0360_leafM (List.take 32 (List.drop 160 base0_0360_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0360_rest : Leaf.restPart base0_0360 base0_0360_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0360_checked : Leaf.check base0_0360 [] base0_0360_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0360) (ok := base0_0360_leaf) (chunks := [(List.take 32 base0_0360_U), (List.take 32 (List.drop 32 base0_0360_U)), (List.take 32 (List.drop 64 base0_0360_U)), (List.take 32 (List.drop 96 base0_0360_U)), (List.take 32 (List.drop 128 base0_0360_U)), (List.take 32 (List.drop 160 base0_0360_U))]) base0_0360_ok rfl ?_ base0_0360_leafM_ok ?_ base0_0360_rest
  · rw [base0_0360_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0360_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0360_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0360_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0360_chunk3
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0360_chunk4
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0360_chunk5

/-- The labels, the sizes of their classes and the ordered edge total of
representative 361. A private group that is empty is not listed. -/
def base0_0361 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 2}, {1, 4}, {2, 3}, {3, 5}, {4, 5}],
   [8, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 2, 1, 3], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0361_nz : NeZero base0_0361.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0361_U : List (Fin base0_0361.n × Fin base0_0361.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((11 : Fin 14), (13 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (11 : Fin 14))]

theorem base0_0361_unknowns : base0_0361.unknownList = base0_0361_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0361_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 5 6), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 1), (.pos (.floor {4, 5} [0, 5, 6, 13]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 3), 1), (.pos (.nosilent 0 9 2 3), 1),
    (.pos (.nosilent 0 10 2 5), 1), (.pos (.sees 0 3 [4, 8, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0361_leafM : List (List ℕ) :=
  [[], [], [9], [], [8289], [], [], [], [], [], [6416]]

/-- The masks are those of the entries. -/
theorem base0_0361_leafM_ok : base0_0361_leafM = base0_0361_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0361_plainE : base0_0361.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0361_inj : Function.Injective base0_0361.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0361_ok : Leaf.okPart base0_0361 [] base0_0361_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0361_chunk0 : Leaf.unkPartM base0_0361_leaf base0_0361_leafM (List.take 32 base0_0361_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0361_chunk1 : Leaf.unkPartM base0_0361_leaf base0_0361_leafM (List.take 32 (List.drop 32 base0_0361_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0361_chunk2 : Leaf.unkPartM base0_0361_leaf base0_0361_leafM (List.take 32 (List.drop 64 base0_0361_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0361_chunk3 : Leaf.unkPartM base0_0361_leaf base0_0361_leafM (List.take 32 (List.drop 96 base0_0361_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0361_chunk4 : Leaf.unkPartM base0_0361_leaf base0_0361_leafM (List.take 32 (List.drop 128 base0_0361_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0361_rest : Leaf.restPart base0_0361 base0_0361_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0361_checked : Leaf.check base0_0361 [] base0_0361_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0361) (ok := base0_0361_leaf) (chunks := [(List.take 32 base0_0361_U), (List.take 32 (List.drop 32 base0_0361_U)), (List.take 32 (List.drop 64 base0_0361_U)), (List.take 32 (List.drop 96 base0_0361_U)), (List.take 32 (List.drop 128 base0_0361_U))]) base0_0361_ok rfl ?_ base0_0361_leafM_ok ?_ base0_0361_rest
  · rw [base0_0361_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0361_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0361_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0361_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0361_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0361_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 362. A private group that is empty is not listed. -/
def base0_0362 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 2}, {1, 4}, {2, 3}, {2, 4}, {3, 5}, {4, 5}],
   [8, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0362_nz : NeZero base0_0362.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0362_U : List (Fin base0_0362.n × Fin base0_0362.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((11 : Fin 15), (14 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (6 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (13 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (12 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (11 : Fin 15))]

theorem base0_0362_unknowns : base0_0362.unknownList = base0_0362_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0362_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 7), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 3), 1), (.pos (.cap 4), 1), (.pos (.cap 5), 1),
    (.pos (.cap 6), 2), (.pos (.paircap 4 6), 2), (.pos (.paircap 5 6), 2),
    (.pos (.floor {1} [0, 2]), 2), (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 7), (.pos (.floor {3, 5} [0, 4, 6, 13]), 2),
    (.pos (.floor {4, 5} [0, 5, 6, 14]), 2), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 9]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7, 8, 11]), 1),
    (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 8, 13]), 1), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9, 10, 12]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 10, 14]), 1),
    (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 13]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12, 14]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 13, 14]), 1),
    (.pos (.contact 0 1), 5), (.pos (.contact 0 2), 3), (.pos (.pair 1 2 (none : Option (Fin 15))), 1),
    (.pos (.nosilent 0 7 1 3), 2), (.pos (.nosilent 0 8 1 4), 3), (.pos (.pair 1 6 (none : Option (Fin 15))), 1),
    (.pos (.nosilent 0 9 2 3), 2), (.pos (.nosilent 0 10 2 5), 3), (.pos (.pair 2 6 (none : Option (Fin 15))), 1),
    (.pos (.sees 0 2 [3, 7, 9, 11, 12]), 3), (.pos (.sees 0 3 [4, 8, 11, 13]), 2), (.pos (.sees 0 4 [5, 10, 12, 14]), 2),
    (.pos (.sees 1 4 [5, 10, 12, 14]), 1), (.pos (.sees 2 3 [4, 8, 11, 13]), 1), (.pos (.sees 4 1 [2, 9, 10]), 1),
    (.pos (.sees 5 0 [1, 7, 8]), 1), (.pos (.sees 6 0 [1, 7, 8]), 1), (.pos (.sees 6 1 [2, 9, 10]), 1),
    (.pos (.sees 6 2 [3, 7, 9, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0362_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [5], [], [8273], [16481], [655], [2459], [8531], [5677], [17509], [10329], [20585], [24689], [], [], [], [], [], [], [], [], [], [6792], [10512], [21536], [21536], [10512], [1540], [386], [386], [1540], [6792]]

/-- The masks are those of the entries. -/
theorem base0_0362_leafM_ok : base0_0362_leafM = base0_0362_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0362_plainE : base0_0362.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0362_inj : Function.Injective base0_0362.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0362_ok : Leaf.okPart base0_0362 [] base0_0362_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0362_chunk0 : Leaf.unkPartM base0_0362_leaf base0_0362_leafM (List.take 32 base0_0362_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0362_chunk1 : Leaf.unkPartM base0_0362_leaf base0_0362_leafM (List.take 32 (List.drop 32 base0_0362_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0362_chunk2 : Leaf.unkPartM base0_0362_leaf base0_0362_leafM (List.take 32 (List.drop 64 base0_0362_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0362_chunk3 : Leaf.unkPartM base0_0362_leaf base0_0362_leafM (List.take 32 (List.drop 96 base0_0362_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0362_chunk4 : Leaf.unkPartM base0_0362_leaf base0_0362_leafM (List.take 32 (List.drop 128 base0_0362_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0362_rest : Leaf.restPart base0_0362 base0_0362_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0362_checked : Leaf.check base0_0362 [] base0_0362_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0362) (ok := base0_0362_leaf) (chunks := [(List.take 32 base0_0362_U), (List.take 32 (List.drop 32 base0_0362_U)), (List.take 32 (List.drop 64 base0_0362_U)), (List.take 32 (List.drop 96 base0_0362_U)), (List.take 32 (List.drop 128 base0_0362_U))]) base0_0362_ok rfl ?_ base0_0362_leafM_ok ?_ base0_0362_rest
  · rw [base0_0362_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0362_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0362_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0362_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0362_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0362_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 363. A private group that is empty is not listed. -/
def base0_0363 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 2}, {1, 4}, {2, 3}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0363_nz : NeZero base0_0363.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0363_U : List (Fin base0_0363.n × Fin base0_0363.n) :=
  [((0 : Fin 16), (0 : Fin 16)), ((0 : Fin 16), (1 : Fin 16)), ((0 : Fin 16), (2 : Fin 16)), ((0 : Fin 16), (3 : Fin 16)), ((0 : Fin 16), (4 : Fin 16)), ((0 : Fin 16), (5 : Fin 16)), ((0 : Fin 16), (6 : Fin 16)), ((0 : Fin 16), (7 : Fin 16)), ((0 : Fin 16), (8 : Fin 16)), ((0 : Fin 16), (9 : Fin 16)), ((0 : Fin 16), (10 : Fin 16)), ((0 : Fin 16), (11 : Fin 16)), ((0 : Fin 16), (12 : Fin 16)), ((0 : Fin 16), (13 : Fin 16)), ((0 : Fin 16), (14 : Fin 16)), ((0 : Fin 16), (15 : Fin 16)), ((1 : Fin 16), (0 : Fin 16)), ((1 : Fin 16), (2 : Fin 16)), ((1 : Fin 16), (3 : Fin 16)), ((1 : Fin 16), (4 : Fin 16)), ((1 : Fin 16), (5 : Fin 16)), ((1 : Fin 16), (6 : Fin 16)), ((1 : Fin 16), (9 : Fin 16)), ((1 : Fin 16), (10 : Fin 16)), ((1 : Fin 16), (11 : Fin 16)), ((1 : Fin 16), (12 : Fin 16)), ((1 : Fin 16), (13 : Fin 16)), ((1 : Fin 16), (14 : Fin 16)), ((1 : Fin 16), (15 : Fin 16)), ((2 : Fin 16), (0 : Fin 16)), ((2 : Fin 16), (1 : Fin 16)), ((2 : Fin 16), (3 : Fin 16)), ((2 : Fin 16), (4 : Fin 16)), ((2 : Fin 16), (5 : Fin 16)), ((2 : Fin 16), (6 : Fin 16)), ((2 : Fin 16), (7 : Fin 16)), ((2 : Fin 16), (8 : Fin 16)), ((2 : Fin 16), (11 : Fin 16)), ((2 : Fin 16), (12 : Fin 16)), ((2 : Fin 16), (13 : Fin 16)), ((2 : Fin 16), (14 : Fin 16)), ((2 : Fin 16), (15 : Fin 16)), ((3 : Fin 16), (0 : Fin 16)), ((3 : Fin 16), (1 : Fin 16)), ((3 : Fin 16), (2 : Fin 16)), ((3 : Fin 16), (4 : Fin 16)), ((3 : Fin 16), (5 : Fin 16)), ((3 : Fin 16), (6 : Fin 16)), ((3 : Fin 16), (8 : Fin 16)), ((3 : Fin 16), (10 : Fin 16)), ((3 : Fin 16), (13 : Fin 16)), ((3 : Fin 16), (14 : Fin 16)), ((3 : Fin 16), (15 : Fin 16)), ((4 : Fin 16), (0 : Fin 16)), ((4 : Fin 16), (1 : Fin 16)), ((4 : Fin 16), (2 : Fin 16)), ((4 : Fin 16), (3 : Fin 16)), ((4 : Fin 16), (5 : Fin 16)), ((4 : Fin 16), (6 : Fin 16)), ((4 : Fin 16), (7 : Fin 16)), ((4 : Fin 16), (9 : Fin 16)), ((4 : Fin 16), (10 : Fin 16)), ((4 : Fin 16), (12 : Fin 16)), ((4 : Fin 16), (15 : Fin 16)), ((5 : Fin 16), (0 : Fin 16)), ((5 : Fin 16), (1 : Fin 16)), ((5 : Fin 16), (2 : Fin 16)), ((5 : Fin 16), (3 : Fin 16)), ((5 : Fin 16), (4 : Fin 16)), ((5 : Fin 16), (6 : Fin 16)), ((5 : Fin 16), (7 : Fin 16)), ((5 : Fin 16), (8 : Fin 16)), ((5 : Fin 16), (9 : Fin 16)), ((5 : Fin 16), (11 : Fin 16)), ((5 : Fin 16), (12 : Fin 16)), ((5 : Fin 16), (14 : Fin 16)), ((6 : Fin 16), (0 : Fin 16)), ((6 : Fin 16), (1 : Fin 16)), ((6 : Fin 16), (2 : Fin 16)), ((6 : Fin 16), (3 : Fin 16)), ((6 : Fin 16), (4 : Fin 16)), ((6 : Fin 16), (5 : Fin 16)), ((6 : Fin 16), (7 : Fin 16)), ((6 : Fin 16), (8 : Fin 16)), ((6 : Fin 16), (9 : Fin 16)), ((6 : Fin 16), (10 : Fin 16)), ((6 : Fin 16), (11 : Fin 16)), ((6 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (0 : Fin 16)), ((7 : Fin 16), (2 : Fin 16)), ((7 : Fin 16), (4 : Fin 16)), ((7 : Fin 16), (5 : Fin 16)), ((7 : Fin 16), (6 : Fin 16)), ((7 : Fin 16), (10 : Fin 16)), ((7 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (14 : Fin 16)), ((7 : Fin 16), (15 : Fin 16)), ((8 : Fin 16), (0 : Fin 16)), ((8 : Fin 16), (2 : Fin 16)), ((8 : Fin 16), (3 : Fin 16)), ((8 : Fin 16), (5 : Fin 16)), ((8 : Fin 16), (6 : Fin 16)), ((8 : Fin 16), (9 : Fin 16)), ((8 : Fin 16), (10 : Fin 16)), ((8 : Fin 16), (12 : Fin 16)), ((8 : Fin 16), (15 : Fin 16)), ((9 : Fin 16), (0 : Fin 16)), ((9 : Fin 16), (1 : Fin 16)), ((9 : Fin 16), (4 : Fin 16)), ((9 : Fin 16), (5 : Fin 16)), ((9 : Fin 16), (6 : Fin 16)), ((9 : Fin 16), (8 : Fin 16)), ((9 : Fin 16), (13 : Fin 16)), ((9 : Fin 16), (14 : Fin 16)), ((9 : Fin 16), (15 : Fin 16)), ((10 : Fin 16), (0 : Fin 16)), ((10 : Fin 16), (1 : Fin 16)), ((10 : Fin 16), (3 : Fin 16)), ((10 : Fin 16), (4 : Fin 16)), ((10 : Fin 16), (6 : Fin 16)), ((10 : Fin 16), (7 : Fin 16)), ((10 : Fin 16), (8 : Fin 16)), ((10 : Fin 16), (11 : Fin 16)), ((10 : Fin 16), (12 : Fin 16)), ((10 : Fin 16), (14 : Fin 16)), ((11 : Fin 16), (0 : Fin 16)), ((11 : Fin 16), (1 : Fin 16)), ((11 : Fin 16), (2 : Fin 16)), ((11 : Fin 16), (5 : Fin 16)), ((11 : Fin 16), (6 : Fin 16)), ((11 : Fin 16), (10 : Fin 16)), ((11 : Fin 16), (15 : Fin 16)), ((12 : Fin 16), (0 : Fin 16)), ((12 : Fin 16), (1 : Fin 16)), ((12 : Fin 16), (2 : Fin 16)), ((12 : Fin 16), (4 : Fin 16)), ((12 : Fin 16), (5 : Fin 16)), ((12 : Fin 16), (8 : Fin 16)), ((12 : Fin 16), (10 : Fin 16)), ((12 : Fin 16), (13 : Fin 16)), ((13 : Fin 16), (0 : Fin 16)), ((13 : Fin 16), (1 : Fin 16)), ((13 : Fin 16), (2 : Fin 16)), ((13 : Fin 16), (3 : Fin 16)), ((13 : Fin 16), (6 : Fin 16)), ((13 : Fin 16), (7 : Fin 16)), ((13 : Fin 16), (9 : Fin 16)), ((13 : Fin 16), (12 : Fin 16)), ((14 : Fin 16), (0 : Fin 16)), ((14 : Fin 16), (1 : Fin 16)), ((14 : Fin 16), (2 : Fin 16)), ((14 : Fin 16), (3 : Fin 16)), ((14 : Fin 16), (5 : Fin 16)), ((14 : Fin 16), (7 : Fin 16)), ((14 : Fin 16), (9 : Fin 16)), ((14 : Fin 16), (10 : Fin 16)), ((15 : Fin 16), (0 : Fin 16)), ((15 : Fin 16), (1 : Fin 16)), ((15 : Fin 16), (2 : Fin 16)), ((15 : Fin 16), (3 : Fin 16)), ((15 : Fin 16), (4 : Fin 16)), ((15 : Fin 16), (7 : Fin 16)), ((15 : Fin 16), (8 : Fin 16)), ((15 : Fin 16), (9 : Fin 16)), ((15 : Fin 16), (11 : Fin 16))]

theorem base0_0363_unknowns : base0_0363.unknownList = base0_0363_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0363_leaf : List (Row 16 × ℤ) :=
  [
    (.pos (.cap 0), 6), (.pos (.cap 3), 1), (.pos (.cap 4), 1),
    (.pos (.cap 5), 1), (.pos (.cap 6), 1), (.pos (.floor {1} [0, 2]), 1),
    (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {5} [0, 6]), 2), (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 6),
    (.pos (.floor {0, 2} [0, 1, 3, 7]), 1), (.pos (.floor {0, 3} [0, 1, 4, 8]), 1), (.pos (.floor {1, 2} [0, 2, 3, 9]), 1),
    (.pos (.floor {1, 4} [0, 2, 5, 10]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 11, 13]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 12, 14]), 1),
    (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12, 15]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 13, 14, 15]), 1), (.pos (.contact 0 1), 4),
    (.pos (.contact 0 2), 3), (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 3), 3),
    (.pos (.nosilent 0 8 1 4), 3), (.pos (.nosilent 0 9 2 3), 3), (.pos (.nosilent 0 10 2 5), 3),
    (.pos (.sees 0 2 [3, 7, 9, 11, 12]), 2), (.pos (.sees 0 3 [4, 8, 11, 13, 14]), 2), (.pos (.sees 0 4 [5, 10, 13, 15]), 2),
    (.pos (.sees 0 5 [6, 12, 14, 15]), 2), (.pos (.sees 4 1 [2, 9, 10]), 1), (.pos (.sees 5 0 [1, 7, 8]), 1),
    (.pos (.sees 6 0 [1, 7, 8]), 1), (.pos (.sees 6 1 [2, 9, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0363_leafM : List (List ℕ) :=
  [[], [], [], [], [], [5], [17], [65], [], [139], [275], [525], [1061], [10297], [22617], [36969], [57457], [], [], [], [], [], [], [], [6792], [26896], [42016], [53312], [1540], [386], [386], [1540]]

/-- The masks are those of the entries. -/
theorem base0_0363_leafM_ok : base0_0363_leafM = base0_0363_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0363_plainE : base0_0363.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0363_inj : Function.Injective base0_0363.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0363_ok : Leaf.okPart base0_0363 [] base0_0363_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0363_chunk0 : Leaf.unkPartM base0_0363_leaf base0_0363_leafM (List.take 32 base0_0363_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0363_chunk1 : Leaf.unkPartM base0_0363_leaf base0_0363_leafM (List.take 32 (List.drop 32 base0_0363_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0363_chunk2 : Leaf.unkPartM base0_0363_leaf base0_0363_leafM (List.take 32 (List.drop 64 base0_0363_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0363_chunk3 : Leaf.unkPartM base0_0363_leaf base0_0363_leafM (List.take 32 (List.drop 96 base0_0363_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0363_chunk4 : Leaf.unkPartM base0_0363_leaf base0_0363_leafM (List.take 32 (List.drop 128 base0_0363_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 5. -/
theorem base0_0363_chunk5 : Leaf.unkPartM base0_0363_leaf base0_0363_leafM (List.take 32 (List.drop 160 base0_0363_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0363_rest : Leaf.restPart base0_0363 base0_0363_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0363_checked : Leaf.check base0_0363 [] base0_0363_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0363) (ok := base0_0363_leaf) (chunks := [(List.take 32 base0_0363_U), (List.take 32 (List.drop 32 base0_0363_U)), (List.take 32 (List.drop 64 base0_0363_U)), (List.take 32 (List.drop 96 base0_0363_U)), (List.take 32 (List.drop 128 base0_0363_U)), (List.take 32 (List.drop 160 base0_0363_U))]) base0_0363_ok rfl ?_ base0_0363_leafM_ok ?_ base0_0363_rest
  · rw [base0_0363_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0363_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0363_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0363_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0363_chunk3
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0363_chunk4
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0363_chunk5

/-- The labels, the sizes of their classes and the ordered edge total of
representative 364. A private group that is empty is not listed. -/
def base0_0364 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 2}, {1, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0364_nz : NeZero base0_0364.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0364_U : List (Fin base0_0364.n × Fin base0_0364.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((11 : Fin 15), (12 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (6 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (11 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (9 : Fin 15))]

theorem base0_0364_unknowns : base0_0364.unknownList = base0_0364_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0364_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 17), (.pos (.cap 3), 6), (.pos (.cap 4), 3),
    (.pos (.cap 5), 3), (.pos (.cap 6), 3), (.pos (.paircap 4 5), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 17), (.pos (.floor {0, 2} [0, 1, 3, 7]), 6), (.pos (.floor {0, 3} [0, 1, 4, 8]), 3),
    (.pos (.floor {1, 2} [0, 2, 3, 9]), 6), (.pos (.floor {1, 4} [0, 2, 5, 10]), 3), (.pos (.floor {2, 5} [0, 3, 6, 11]), 3),
    (.pos (.floor {3, 4} [0, 4, 5, 12]), 4), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 13]), 3), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 11, 14]), 3),
    (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 12, 13, 14]), 3), (.pos (.contact 0 1), 8), (.pos (.contact 0 2), 8),
    (.pos (.contact 0 4), 2), (.pos (.contact 0 5), 2), (.pos (.contact 0 6), 2),
    (.pos (.nosilent 0 7 1 3), 9), (.pos (.nosilent 0 8 1 4), 9), (.pos (.nosilent 0 9 2 3), 9),
    (.pos (.nosilent 0 10 2 5), 9), (.pos (.sees 0 2 [3, 7, 9, 11]), 2), (.pos (.sees 0 3 [4, 8, 12, 13]), 5),
    (.pos (.sees 0 4 [5, 10, 12, 14]), 5), (.pos (.sees 0 5 [6, 11, 13, 14]), 6), (.pos (.sees 3 3 [4, 8, 12, 13]), 3),
    (.pos (.sees 3 4 [5, 10, 12, 14]), 3), (.pos (.sees 4 1 [2, 9, 10]), 3), (.pos (.sees 5 0 [1, 7, 8]), 3),
    (.pos (.sees 6 0 [1, 7, 8]), 3), (.pos (.sees 6 1 [2, 9, 10]), 3)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0364_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [139], [275], [525], [1061], [2121], [4145], [10329], [18537], [28785], [], [], [], [], [], [], [], [], [], [2696], [12560], [21536], [26688], [12560], [21536], [1540], [386], [386], [1540]]

/-- The masks are those of the entries. -/
theorem base0_0364_leafM_ok : base0_0364_leafM = base0_0364_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0364_plainE : base0_0364.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0364_inj : Function.Injective base0_0364.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0364_ok : Leaf.okPart base0_0364 [] base0_0364_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0364_chunk0 : Leaf.unkPartM base0_0364_leaf base0_0364_leafM (List.take 32 base0_0364_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0364_chunk1 : Leaf.unkPartM base0_0364_leaf base0_0364_leafM (List.take 32 (List.drop 32 base0_0364_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0364_chunk2 : Leaf.unkPartM base0_0364_leaf base0_0364_leafM (List.take 32 (List.drop 64 base0_0364_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0364_chunk3 : Leaf.unkPartM base0_0364_leaf base0_0364_leafM (List.take 32 (List.drop 96 base0_0364_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0364_chunk4 : Leaf.unkPartM base0_0364_leaf base0_0364_leafM (List.take 32 (List.drop 128 base0_0364_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0364_rest : Leaf.restPart base0_0364 base0_0364_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0364_checked : Leaf.check base0_0364 [] base0_0364_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0364) (ok := base0_0364_leaf) (chunks := [(List.take 32 base0_0364_U), (List.take 32 (List.drop 32 base0_0364_U)), (List.take 32 (List.drop 64 base0_0364_U)), (List.take 32 (List.drop 96 base0_0364_U)), (List.take 32 (List.drop 128 base0_0364_U))]) base0_0364_ok rfl ?_ base0_0364_leafM_ok ?_ base0_0364_rest
  · rw [base0_0364_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0364_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0364_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0364_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0364_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0364_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 365. A private group that is empty is not listed. -/
def base0_0365 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 4}, {1, 5}, {2, 3}, {4, 5}],
   [8, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 3, 3], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0365_nz : NeZero base0_0365.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0365_U : List (Fin base0_0365.n × Fin base0_0365.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (6 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((11 : Fin 13), (12 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (11 : Fin 13))]

theorem base0_0365_unknowns : base0_0365.unknownList = base0_0365_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0365_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 3 4), 1), (.pos (.paircap 5 6), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 1), (.pos (.floor {2, 3} [0, 3, 4, 11]), 1), (.pos (.floor {4, 5} [0, 5, 6, 12]), 1),
    (.pos (.impossibleFloor {0, 2, 3} [0, 1, 3, 4, 7, 8, 11]), 1), (.pos (.impossibleFloor {1, 4, 5} [0, 2, 5, 6, 9, 10, 12]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 3), 1), (.pos (.nosilent 0 8 1 4), 1),
    (.pos (.nosilent 0 9 2 5), 1), (.pos (.nosilent 0 10 2 6), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0365_leafM : List (List ℕ) :=
  [[], [], [], [], [2073], [4193], [], [], [], [], [], [], [], []]

/-- The masks are those of the entries. -/
theorem base0_0365_leafM_ok : base0_0365_leafM = base0_0365_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0365_plainE : base0_0365.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0365_inj : Function.Injective base0_0365.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0365_ok : Leaf.okPart base0_0365 [] base0_0365_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0365_chunk0 : Leaf.unkPartM base0_0365_leaf base0_0365_leafM (List.take 32 base0_0365_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0365_chunk1 : Leaf.unkPartM base0_0365_leaf base0_0365_leafM (List.take 32 (List.drop 32 base0_0365_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0365_chunk2 : Leaf.unkPartM base0_0365_leaf base0_0365_leafM (List.take 32 (List.drop 64 base0_0365_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0365_chunk3 : Leaf.unkPartM base0_0365_leaf base0_0365_leafM (List.take 32 (List.drop 96 base0_0365_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0365_rest : Leaf.restPart base0_0365 base0_0365_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0365_checked : Leaf.check base0_0365 [] base0_0365_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0365) (ok := base0_0365_leaf) (chunks := [(List.take 32 base0_0365_U), (List.take 32 (List.drop 32 base0_0365_U)), (List.take 32 (List.drop 64 base0_0365_U)), (List.take 32 (List.drop 96 base0_0365_U))]) base0_0365_ok rfl ?_ base0_0365_leafM_ok ?_ base0_0365_rest
  · rw [base0_0365_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0365_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0365_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0365_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0365_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 366. A private group that is empty is not listed. -/
def base0_0366 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 4}, {1, 5}, {2, 3}, {2, 4}, {3, 5}, {4, 5}],
   [8, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 2, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0366_nz : NeZero base0_0366.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0366_U : List (Fin base0_0366.n × Fin base0_0366.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((11 : Fin 15), (14 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (6 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (13 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (12 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (11 : Fin 15))]

theorem base0_0366_unknowns : base0_0366.unknownList = base0_0366_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0366_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 8), (.pos (.cap 1), 2), (.pos (.cap 2), 2),
    (.pos (.cap 3), 2), (.pos (.cap 4), 2), (.pos (.cap 5), 2),
    (.pos (.cap 6), 2), (.pos (.paircap 7 9), 1), (.pos (.paircap 8 10), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 8), (.pos (.floor {0, 2} [0, 1, 3, 7]), 1), (.pos (.floor {0, 3} [0, 1, 4, 8]), 1),
    (.pos (.floor {1, 4} [0, 2, 5, 9]), 1), (.pos (.floor {1, 5} [0, 2, 6, 10]), 1), (.pos (.floor {2, 4} [0, 3, 5, 12]), 1),
    (.pos (.floor {3, 5} [0, 4, 6, 13]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7, 8, 11]), 2), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 9, 10, 14]), 2),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 11, 12]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 13]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12, 14]), 1),
    (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 13, 14]), 1), (.pos (.floor {0, 1, 2, 4} [0, 1, 2, 3, 5, 7, 9, 12]), 1), (.pos (.floor {0, 1, 3, 5} [0, 1, 2, 4, 6, 8, 10, 13]), 1),
    (.pos (.contact 0 1), 4), (.pos (.contact 0 2), 4), (.pos (.pair 1 2 (none : Option (Fin 15))), 2),
    (.pos (.nosilent 0 7 1 3), 2), (.pos (.nosilent 0 8 1 4), 2), (.pos (.pair 1 5 (none : Option (Fin 15))), 1),
    (.pos (.pair 1 6 (none : Option (Fin 15))), 1), (.pos (.pair 2 3 (none : Option (Fin 15))), 1), (.pos (.pair 2 4 (none : Option (Fin 15))), 1),
    (.pos (.nosilent 0 9 2 5), 2), (.pos (.nosilent 0 10 2 6), 2), (.pos (.sees 0 2 [3, 7, 11, 12]), 2),
    (.pos (.sees 0 3 [4, 8, 11, 13]), 2), (.pos (.sees 0 4 [5, 9, 12, 14]), 2), (.pos (.sees 0 5 [6, 10, 13, 14]), 2),
    (.pos (.sees 1 4 [5, 9, 12, 14]), 1), (.pos (.sees 1 5 [6, 10, 13, 14]), 1), (.pos (.sees 2 2 [3, 7, 11, 12]), 1),
    (.pos (.sees 2 3 [4, 8, 11, 13]), 1), (.pos (.sees 3 1 [2, 9, 10]), 1), (.pos (.sees 3 5 [6, 10, 13, 14]), 1),
    (.pos (.sees 4 1 [2, 9, 10]), 1), (.pos (.sees 4 4 [5, 9, 12, 14]), 1), (.pos (.sees 5 0 [1, 7, 8]), 1),
    (.pos (.sees 5 3 [4, 8, 11, 13]), 1), (.pos (.sees 6 0 [1, 7, 8]), 1), (.pos (.sees 6 2 [3, 7, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0366_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [139], [275], [549], [1093], [4137], [8273], [2459], [18021], [6201], [10329], [20585], [24689], [4783], [9559], [], [], [], [], [], [], [], [], [], [], [], [6280], [10512], [21024], [25664], [21024], [25664], [6280], [10512], [1540], [25664], [1540], [21024], [386], [10512], [386], [6280]]

/-- The masks are those of the entries. -/
theorem base0_0366_leafM_ok : base0_0366_leafM = base0_0366_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0366_plainE : base0_0366.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0366_inj : Function.Injective base0_0366.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0366_ok : Leaf.okPart base0_0366 [] base0_0366_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0366_chunk0 : Leaf.unkPartM base0_0366_leaf base0_0366_leafM (List.take 32 base0_0366_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0366_chunk1 : Leaf.unkPartM base0_0366_leaf base0_0366_leafM (List.take 32 (List.drop 32 base0_0366_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0366_chunk2 : Leaf.unkPartM base0_0366_leaf base0_0366_leafM (List.take 32 (List.drop 64 base0_0366_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0366_chunk3 : Leaf.unkPartM base0_0366_leaf base0_0366_leafM (List.take 32 (List.drop 96 base0_0366_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0366_chunk4 : Leaf.unkPartM base0_0366_leaf base0_0366_leafM (List.take 32 (List.drop 128 base0_0366_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0366_rest : Leaf.restPart base0_0366 base0_0366_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0366_checked : Leaf.check base0_0366 [] base0_0366_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0366) (ok := base0_0366_leaf) (chunks := [(List.take 32 base0_0366_U), (List.take 32 (List.drop 32 base0_0366_U)), (List.take 32 (List.drop 64 base0_0366_U)), (List.take 32 (List.drop 96 base0_0366_U)), (List.take 32 (List.drop 128 base0_0366_U))]) base0_0366_ok rfl ?_ base0_0366_leafM_ok ?_ base0_0366_rest
  · rw [base0_0366_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0366_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0366_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0366_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0366_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0366_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 367. A private group that is empty is not listed. -/
def base0_0367 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 4}, {1, 5}, {2, 3}, {2, 4}, {3, 5}, {4, 5}],
   [8, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0367_nz : NeZero base0_0367.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0367_U : List (Fin base0_0367.n × Fin base0_0367.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((11 : Fin 15), (14 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (6 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (13 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (12 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (11 : Fin 15))]

theorem base0_0367_unknowns : base0_0367.unknownList = base0_0367_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0367_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 3), 1), (.pos (.cap 6), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 2), (.pos (.floor {0, 2} [0, 1, 3, 7]), 1), (.pos (.floor {1, 5} [0, 2, 6, 10]), 1),
    (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 13]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12, 14]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 3), 1), (.pos (.nosilent 0 8 1 4), 1),
    (.pos (.nosilent 0 9 2 5), 1), (.pos (.nosilent 0 10 2 6), 1), (.pos (.sees 0 3 [4, 8, 11, 13]), 1),
    (.pos (.sees 0 4 [5, 9, 12, 14]), 1), (.pos (.sees 3 1 [2, 9, 10]), 1), (.pos (.sees 6 0 [1, 7, 8]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0367_leafM : List (List ℕ) :=
  [[], [], [], [], [139], [1093], [10329], [20585], [], [], [], [], [], [], [10512], [21024], [1540], [386]]

/-- The masks are those of the entries. -/
theorem base0_0367_leafM_ok : base0_0367_leafM = base0_0367_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0367_plainE : base0_0367.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0367_inj : Function.Injective base0_0367.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0367_ok : Leaf.okPart base0_0367 [] base0_0367_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0367_chunk0 : Leaf.unkPartM base0_0367_leaf base0_0367_leafM (List.take 32 base0_0367_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0367_chunk1 : Leaf.unkPartM base0_0367_leaf base0_0367_leafM (List.take 32 (List.drop 32 base0_0367_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0367_chunk2 : Leaf.unkPartM base0_0367_leaf base0_0367_leafM (List.take 32 (List.drop 64 base0_0367_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0367_chunk3 : Leaf.unkPartM base0_0367_leaf base0_0367_leafM (List.take 32 (List.drop 96 base0_0367_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0367_chunk4 : Leaf.unkPartM base0_0367_leaf base0_0367_leafM (List.take 32 (List.drop 128 base0_0367_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0367_rest : Leaf.restPart base0_0367 base0_0367_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0367_checked : Leaf.check base0_0367 [] base0_0367_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0367) (ok := base0_0367_leaf) (chunks := [(List.take 32 base0_0367_U), (List.take 32 (List.drop 32 base0_0367_U)), (List.take 32 (List.drop 64 base0_0367_U)), (List.take 32 (List.drop 96 base0_0367_U)), (List.take 32 (List.drop 128 base0_0367_U))]) base0_0367_ok rfl ?_ base0_0367_leafM_ok ?_ base0_0367_rest
  · rw [base0_0367_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0367_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0367_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0367_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0367_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0367_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 368. A private group that is empty is not listed. -/
def base0_0368 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 4}, {1, 5}, {2, 3}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0368_nz : NeZero base0_0368.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0368_U : List (Fin base0_0368.n × Fin base0_0368.n) :=
  [((0 : Fin 17), (0 : Fin 17)), ((0 : Fin 17), (1 : Fin 17)), ((0 : Fin 17), (2 : Fin 17)), ((0 : Fin 17), (3 : Fin 17)), ((0 : Fin 17), (4 : Fin 17)), ((0 : Fin 17), (5 : Fin 17)), ((0 : Fin 17), (6 : Fin 17)), ((0 : Fin 17), (7 : Fin 17)), ((0 : Fin 17), (8 : Fin 17)), ((0 : Fin 17), (9 : Fin 17)), ((0 : Fin 17), (10 : Fin 17)), ((0 : Fin 17), (11 : Fin 17)), ((0 : Fin 17), (12 : Fin 17)), ((0 : Fin 17), (13 : Fin 17)), ((0 : Fin 17), (14 : Fin 17)), ((0 : Fin 17), (15 : Fin 17)), ((0 : Fin 17), (16 : Fin 17)), ((1 : Fin 17), (0 : Fin 17)), ((1 : Fin 17), (2 : Fin 17)), ((1 : Fin 17), (3 : Fin 17)), ((1 : Fin 17), (4 : Fin 17)), ((1 : Fin 17), (5 : Fin 17)), ((1 : Fin 17), (6 : Fin 17)), ((1 : Fin 17), (9 : Fin 17)), ((1 : Fin 17), (10 : Fin 17)), ((1 : Fin 17), (11 : Fin 17)), ((1 : Fin 17), (12 : Fin 17)), ((1 : Fin 17), (13 : Fin 17)), ((1 : Fin 17), (14 : Fin 17)), ((1 : Fin 17), (15 : Fin 17)), ((1 : Fin 17), (16 : Fin 17)), ((2 : Fin 17), (0 : Fin 17)), ((2 : Fin 17), (1 : Fin 17)), ((2 : Fin 17), (3 : Fin 17)), ((2 : Fin 17), (4 : Fin 17)), ((2 : Fin 17), (5 : Fin 17)), ((2 : Fin 17), (6 : Fin 17)), ((2 : Fin 17), (7 : Fin 17)), ((2 : Fin 17), (8 : Fin 17)), ((2 : Fin 17), (11 : Fin 17)), ((2 : Fin 17), (12 : Fin 17)), ((2 : Fin 17), (13 : Fin 17)), ((2 : Fin 17), (14 : Fin 17)), ((2 : Fin 17), (15 : Fin 17)), ((2 : Fin 17), (16 : Fin 17)), ((3 : Fin 17), (0 : Fin 17)), ((3 : Fin 17), (1 : Fin 17)), ((3 : Fin 17), (2 : Fin 17)), ((3 : Fin 17), (4 : Fin 17)), ((3 : Fin 17), (5 : Fin 17)), ((3 : Fin 17), (6 : Fin 17)), ((3 : Fin 17), (8 : Fin 17)), ((3 : Fin 17), (9 : Fin 17)), ((3 : Fin 17), (10 : Fin 17)), ((3 : Fin 17), (14 : Fin 17)), ((3 : Fin 17), (15 : Fin 17)), ((3 : Fin 17), (16 : Fin 17)), ((4 : Fin 17), (0 : Fin 17)), ((4 : Fin 17), (1 : Fin 17)), ((4 : Fin 17), (2 : Fin 17)), ((4 : Fin 17), (3 : Fin 17)), ((4 : Fin 17), (5 : Fin 17)), ((4 : Fin 17), (6 : Fin 17)), ((4 : Fin 17), (7 : Fin 17)), ((4 : Fin 17), (9 : Fin 17)), ((4 : Fin 17), (10 : Fin 17)), ((4 : Fin 17), (12 : Fin 17)), ((4 : Fin 17), (13 : Fin 17)), ((4 : Fin 17), (16 : Fin 17)), ((5 : Fin 17), (0 : Fin 17)), ((5 : Fin 17), (1 : Fin 17)), ((5 : Fin 17), (2 : Fin 17)), ((5 : Fin 17), (3 : Fin 17)), ((5 : Fin 17), (4 : Fin 17)), ((5 : Fin 17), (6 : Fin 17)), ((5 : Fin 17), (7 : Fin 17)), ((5 : Fin 17), (8 : Fin 17)), ((5 : Fin 17), (10 : Fin 17)), ((5 : Fin 17), (11 : Fin 17)), ((5 : Fin 17), (13 : Fin 17)), ((5 : Fin 17), (15 : Fin 17)), ((6 : Fin 17), (0 : Fin 17)), ((6 : Fin 17), (1 : Fin 17)), ((6 : Fin 17), (2 : Fin 17)), ((6 : Fin 17), (3 : Fin 17)), ((6 : Fin 17), (4 : Fin 17)), ((6 : Fin 17), (5 : Fin 17)), ((6 : Fin 17), (7 : Fin 17)), ((6 : Fin 17), (8 : Fin 17)), ((6 : Fin 17), (9 : Fin 17)), ((6 : Fin 17), (11 : Fin 17)), ((6 : Fin 17), (12 : Fin 17)), ((6 : Fin 17), (14 : Fin 17)), ((7 : Fin 17), (0 : Fin 17)), ((7 : Fin 17), (2 : Fin 17)), ((7 : Fin 17), (4 : Fin 17)), ((7 : Fin 17), (5 : Fin 17)), ((7 : Fin 17), (6 : Fin 17)), ((7 : Fin 17), (9 : Fin 17)), ((7 : Fin 17), (10 : Fin 17)), ((7 : Fin 17), (14 : Fin 17)), ((7 : Fin 17), (15 : Fin 17)), ((7 : Fin 17), (16 : Fin 17)), ((8 : Fin 17), (0 : Fin 17)), ((8 : Fin 17), (2 : Fin 17)), ((8 : Fin 17), (3 : Fin 17)), ((8 : Fin 17), (5 : Fin 17)), ((8 : Fin 17), (6 : Fin 17)), ((8 : Fin 17), (9 : Fin 17)), ((8 : Fin 17), (10 : Fin 17)), ((8 : Fin 17), (12 : Fin 17)), ((8 : Fin 17), (13 : Fin 17)), ((8 : Fin 17), (16 : Fin 17)), ((9 : Fin 17), (0 : Fin 17)), ((9 : Fin 17), (1 : Fin 17)), ((9 : Fin 17), (3 : Fin 17)), ((9 : Fin 17), (4 : Fin 17)), ((9 : Fin 17), (6 : Fin 17)), ((9 : Fin 17), (7 : Fin 17)), ((9 : Fin 17), (8 : Fin 17)), ((9 : Fin 17), (11 : Fin 17)), ((9 : Fin 17), (13 : Fin 17)), ((9 : Fin 17), (15 : Fin 17)), ((10 : Fin 17), (0 : Fin 17)), ((10 : Fin 17), (1 : Fin 17)), ((10 : Fin 17), (3 : Fin 17)), ((10 : Fin 17), (4 : Fin 17)), ((10 : Fin 17), (5 : Fin 17)), ((10 : Fin 17), (7 : Fin 17)), ((10 : Fin 17), (8 : Fin 17)), ((10 : Fin 17), (11 : Fin 17)), ((10 : Fin 17), (12 : Fin 17)), ((10 : Fin 17), (14 : Fin 17)), ((11 : Fin 17), (0 : Fin 17)), ((11 : Fin 17), (1 : Fin 17)), ((11 : Fin 17), (2 : Fin 17)), ((11 : Fin 17), (5 : Fin 17)), ((11 : Fin 17), (6 : Fin 17)), ((11 : Fin 17), (9 : Fin 17)), ((11 : Fin 17), (10 : Fin 17)), ((11 : Fin 17), (16 : Fin 17)), ((12 : Fin 17), (0 : Fin 17)), ((12 : Fin 17), (1 : Fin 17)), ((12 : Fin 17), (2 : Fin 17)), ((12 : Fin 17), (4 : Fin 17)), ((12 : Fin 17), (6 : Fin 17)), ((12 : Fin 17), (8 : Fin 17)), ((12 : Fin 17), (10 : Fin 17)), ((12 : Fin 17), (15 : Fin 17)), ((13 : Fin 17), (0 : Fin 17)), ((13 : Fin 17), (1 : Fin 17)), ((13 : Fin 17), (2 : Fin 17)), ((13 : Fin 17), (4 : Fin 17)), ((13 : Fin 17), (5 : Fin 17)), ((13 : Fin 17), (8 : Fin 17)), ((13 : Fin 17), (9 : Fin 17)), ((13 : Fin 17), (14 : Fin 17)), ((14 : Fin 17), (0 : Fin 17)), ((14 : Fin 17), (1 : Fin 17)), ((14 : Fin 17), (2 : Fin 17)), ((14 : Fin 17), (3 : Fin 17)), ((14 : Fin 17), (6 : Fin 17)), ((14 : Fin 17), (7 : Fin 17)), ((14 : Fin 17), (10 : Fin 17)), ((14 : Fin 17), (13 : Fin 17)), ((15 : Fin 17), (0 : Fin 17)), ((15 : Fin 17), (1 : Fin 17)), ((15 : Fin 17), (2 : Fin 17)), ((15 : Fin 17), (3 : Fin 17)), ((15 : Fin 17), (5 : Fin 17)), ((15 : Fin 17), (7 : Fin 17)), ((15 : Fin 17), (9 : Fin 17)), ((15 : Fin 17), (12 : Fin 17)), ((16 : Fin 17), (0 : Fin 17)), ((16 : Fin 17), (1 : Fin 17)), ((16 : Fin 17), (2 : Fin 17)), ((16 : Fin 17), (3 : Fin 17)), ((16 : Fin 17), (4 : Fin 17)), ((16 : Fin 17), (7 : Fin 17)), ((16 : Fin 17), (8 : Fin 17)), ((16 : Fin 17), (11 : Fin 17))]

theorem base0_0368_unknowns : base0_0368.unknownList = base0_0368_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0368_leaf : List (Row 17 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 3), 1), (.pos (.cap 4), 1),
    (.pos (.cap 5), 1), (.pos (.cap 6), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 4),
    (.pos (.floor {0, 2} [0, 1, 3, 7]), 1), (.pos (.floor {0, 3} [0, 1, 4, 8]), 1), (.pos (.floor {1, 4} [0, 2, 5, 9]), 1),
    (.pos (.floor {1, 5} [0, 2, 6, 10]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 11, 12, 14]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 13, 15]), 1),
    (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12, 13, 16]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 14, 15, 16]), 1), (.pos (.contact 0 1), 2),
    (.pos (.contact 0 2), 2), (.pos (.nosilent 0 7 1 3), 2), (.pos (.nosilent 0 8 1 4), 2),
    (.pos (.nosilent 0 9 2 5), 2), (.pos (.nosilent 0 10 2 6), 2), (.pos (.sees 0 2 [3, 7, 11, 12, 13]), 1),
    (.pos (.sees 0 3 [4, 8, 11, 14, 15]), 1), (.pos (.sees 0 4 [5, 9, 12, 14, 16]), 1), (.pos (.sees 0 5 [6, 10, 13, 15, 16]), 1),
    (.pos (.sees 3 1 [2, 9, 10]), 1), (.pos (.sees 4 1 [2, 9, 10]), 1), (.pos (.sees 5 0 [1, 7, 8]), 1),
    (.pos (.sees 6 0 [1, 7, 8]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0368_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [139], [275], [549], [1093], [22585], [43097], [77929], [114801], [], [], [], [], [], [], [14472], [51472], [86560], [107584], [1540], [1540], [386], [386]]

/-- The masks are those of the entries. -/
theorem base0_0368_leafM_ok : base0_0368_leafM = base0_0368_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0368_plainE : base0_0368.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0368_inj : Function.Injective base0_0368.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0368_ok : Leaf.okPart base0_0368 [] base0_0368_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0368_chunk0 : Leaf.unkPartM base0_0368_leaf base0_0368_leafM (List.take 32 base0_0368_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0368_chunk1 : Leaf.unkPartM base0_0368_leaf base0_0368_leafM (List.take 32 (List.drop 32 base0_0368_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0368_chunk2 : Leaf.unkPartM base0_0368_leaf base0_0368_leafM (List.take 32 (List.drop 64 base0_0368_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0368_chunk3 : Leaf.unkPartM base0_0368_leaf base0_0368_leafM (List.take 32 (List.drop 96 base0_0368_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0368_chunk4 : Leaf.unkPartM base0_0368_leaf base0_0368_leafM (List.take 32 (List.drop 128 base0_0368_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 5. -/
theorem base0_0368_chunk5 : Leaf.unkPartM base0_0368_leaf base0_0368_leafM (List.take 32 (List.drop 160 base0_0368_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0368_rest : Leaf.restPart base0_0368 base0_0368_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0368_checked : Leaf.check base0_0368 [] base0_0368_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0368) (ok := base0_0368_leaf) (chunks := [(List.take 32 base0_0368_U), (List.take 32 (List.drop 32 base0_0368_U)), (List.take 32 (List.drop 64 base0_0368_U)), (List.take 32 (List.drop 96 base0_0368_U)), (List.take 32 (List.drop 128 base0_0368_U)), (List.take 32 (List.drop 160 base0_0368_U))]) base0_0368_ok rfl ?_ base0_0368_leafM_ok ?_ base0_0368_rest
  · rw [base0_0368_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0368_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0368_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0368_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0368_chunk3
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0368_chunk4
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0368_chunk5

/-- The labels, the sizes of their classes and the ordered edge total of
representative 369. A private group that is empty is not listed. -/
def base0_0369 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 4}, {1, 5}, {2, 4}, {3, 5}],
   [8, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 3, 3], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0369_nz : NeZero base0_0369.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0369_U : List (Fin base0_0369.n × Fin base0_0369.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (6 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((11 : Fin 13), (12 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (11 : Fin 13))]

theorem base0_0369_unknowns : base0_0369.unknownList = base0_0369_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0369_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 3 5), 1), (.pos (.paircap 4 6), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 1), (.pos (.floor {2, 4} [0, 3, 5, 11]), 1), (.pos (.floor {3, 5} [0, 4, 6, 12]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 3), 1),
    (.pos (.nosilent 0 8 1 4), 1), (.pos (.nosilent 0 9 2 5), 1), (.pos (.nosilent 0 10 2 6), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0369_leafM : List (List ℕ) :=
  [[], [], [], [], [2089], [4177], [], [], [], [], [], []]

/-- The masks are those of the entries. -/
theorem base0_0369_leafM_ok : base0_0369_leafM = base0_0369_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0369_plainE : base0_0369.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0369_inj : Function.Injective base0_0369.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0369_ok : Leaf.okPart base0_0369 [] base0_0369_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0369_chunk0 : Leaf.unkPartM base0_0369_leaf base0_0369_leafM (List.take 32 base0_0369_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0369_chunk1 : Leaf.unkPartM base0_0369_leaf base0_0369_leafM (List.take 32 (List.drop 32 base0_0369_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0369_chunk2 : Leaf.unkPartM base0_0369_leaf base0_0369_leafM (List.take 32 (List.drop 64 base0_0369_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0369_chunk3 : Leaf.unkPartM base0_0369_leaf base0_0369_leafM (List.take 32 (List.drop 96 base0_0369_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0369_rest : Leaf.restPart base0_0369 base0_0369_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0369_checked : Leaf.check base0_0369 [] base0_0369_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0369) (ok := base0_0369_leaf) (chunks := [(List.take 32 base0_0369_U), (List.take 32 (List.drop 32 base0_0369_U)), (List.take 32 (List.drop 64 base0_0369_U)), (List.take 32 (List.drop 96 base0_0369_U))]) base0_0369_ok rfl ?_ base0_0369_leafM_ok ?_ base0_0369_rest
  · rw [base0_0369_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0369_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0369_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0369_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0369_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 370. A private group that is empty is not listed. -/
def base0_0370 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 4}, {1, 5}, {2, 4}, {2, 5}, {3, 4}, {3, 5}],
   [8, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 2, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0370_nz : NeZero base0_0370.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0370_U : List (Fin base0_0370.n × Fin base0_0370.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (14 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((11 : Fin 15), (14 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (13 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (6 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (12 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (5 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (11 : Fin 15))]

theorem base0_0370_unknowns : base0_0370.unknownList = base0_0370_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0370_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 5), 1), (.pos (.cap 6), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2]), 2), (.pos (.floor {1, 4} [0, 2, 5, 9]), 1), (.pos (.floor {1, 5} [0, 2, 6, 10]), 1),
    (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 11, 12]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 13, 14]), 1), (.pos (.contact 0 1), 2),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.nosilent 0 8 1 4), 1), (.pos (.nosilent 0 9 2 5), 1),
    (.pos (.nosilent 0 10 2 6), 1), (.pos (.sees 0 2 [3, 7, 11, 12]), 1), (.pos (.sees 0 3 [4, 8, 13, 14]), 1),
    (.pos (.sees 5 0 [1, 7, 8]), 1), (.pos (.sees 6 0 [1, 7, 8]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0370_leafM : List (List ℕ) :=
  [[], [], [], [], [549], [1093], [6249], [24689], [], [], [], [], [], [6280], [24848], [386], [386]]

/-- The masks are those of the entries. -/
theorem base0_0370_leafM_ok : base0_0370_leafM = base0_0370_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0370_plainE : base0_0370.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0370_inj : Function.Injective base0_0370.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0370_ok : Leaf.okPart base0_0370 [] base0_0370_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0370_chunk0 : Leaf.unkPartM base0_0370_leaf base0_0370_leafM (List.take 32 base0_0370_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0370_chunk1 : Leaf.unkPartM base0_0370_leaf base0_0370_leafM (List.take 32 (List.drop 32 base0_0370_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0370_chunk2 : Leaf.unkPartM base0_0370_leaf base0_0370_leafM (List.take 32 (List.drop 64 base0_0370_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0370_chunk3 : Leaf.unkPartM base0_0370_leaf base0_0370_leafM (List.take 32 (List.drop 96 base0_0370_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0370_chunk4 : Leaf.unkPartM base0_0370_leaf base0_0370_leafM (List.take 32 (List.drop 128 base0_0370_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0370_rest : Leaf.restPart base0_0370 base0_0370_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0370_checked : Leaf.check base0_0370 [] base0_0370_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0370) (ok := base0_0370_leaf) (chunks := [(List.take 32 base0_0370_U), (List.take 32 (List.drop 32 base0_0370_U)), (List.take 32 (List.drop 64 base0_0370_U)), (List.take 32 (List.drop 96 base0_0370_U)), (List.take 32 (List.drop 128 base0_0370_U))]) base0_0370_ok rfl ?_ base0_0370_leafM_ok ?_ base0_0370_rest
  · rw [base0_0370_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0370_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0370_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0370_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0370_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0370_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 371. A private group that is empty is not listed. -/
def base0_0371 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 3}, {3, 5}, {4, 5}],
   [8, 4, 4, 3, 2, 2, 1, 2, 3, 1, 4], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0371_nz : NeZero base0_0371.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0371_U : List (Fin base0_0371.n × Fin base0_0371.n) :=
  [((0 : Fin 11), (0 : Fin 11)), ((0 : Fin 11), (1 : Fin 11)), ((0 : Fin 11), (2 : Fin 11)), ((0 : Fin 11), (3 : Fin 11)), ((0 : Fin 11), (4 : Fin 11)), ((0 : Fin 11), (5 : Fin 11)), ((0 : Fin 11), (6 : Fin 11)), ((0 : Fin 11), (7 : Fin 11)), ((0 : Fin 11), (8 : Fin 11)), ((0 : Fin 11), (9 : Fin 11)), ((0 : Fin 11), (10 : Fin 11)), ((1 : Fin 11), (0 : Fin 11)), ((1 : Fin 11), (2 : Fin 11)), ((1 : Fin 11), (3 : Fin 11)), ((1 : Fin 11), (4 : Fin 11)), ((1 : Fin 11), (5 : Fin 11)), ((1 : Fin 11), (6 : Fin 11)), ((1 : Fin 11), (8 : Fin 11)), ((1 : Fin 11), (9 : Fin 11)), ((1 : Fin 11), (10 : Fin 11)), ((2 : Fin 11), (0 : Fin 11)), ((2 : Fin 11), (1 : Fin 11)), ((2 : Fin 11), (3 : Fin 11)), ((2 : Fin 11), (4 : Fin 11)), ((2 : Fin 11), (5 : Fin 11)), ((2 : Fin 11), (6 : Fin 11)), ((2 : Fin 11), (8 : Fin 11)), ((2 : Fin 11), (9 : Fin 11)), ((2 : Fin 11), (10 : Fin 11)), ((3 : Fin 11), (0 : Fin 11)), ((3 : Fin 11), (1 : Fin 11)), ((3 : Fin 11), (2 : Fin 11)), ((3 : Fin 11), (4 : Fin 11)), ((3 : Fin 11), (5 : Fin 11)), ((3 : Fin 11), (6 : Fin 11)), ((3 : Fin 11), (7 : Fin 11)), ((3 : Fin 11), (9 : Fin 11)), ((3 : Fin 11), (10 : Fin 11)), ((4 : Fin 11), (0 : Fin 11)), ((4 : Fin 11), (1 : Fin 11)), ((4 : Fin 11), (2 : Fin 11)), ((4 : Fin 11), (3 : Fin 11)), ((4 : Fin 11), (5 : Fin 11)), ((4 : Fin 11), (6 : Fin 11)), ((4 : Fin 11), (7 : Fin 11)), ((4 : Fin 11), (10 : Fin 11)), ((5 : Fin 11), (0 : Fin 11)), ((5 : Fin 11), (1 : Fin 11)), ((5 : Fin 11), (2 : Fin 11)), ((5 : Fin 11), (3 : Fin 11)), ((5 : Fin 11), (4 : Fin 11)), ((5 : Fin 11), (6 : Fin 11)), ((5 : Fin 11), (7 : Fin 11)), ((5 : Fin 11), (8 : Fin 11)), ((5 : Fin 11), (9 : Fin 11)), ((6 : Fin 11), (0 : Fin 11)), ((6 : Fin 11), (1 : Fin 11)), ((6 : Fin 11), (2 : Fin 11)), ((6 : Fin 11), (3 : Fin 11)), ((6 : Fin 11), (4 : Fin 11)), ((6 : Fin 11), (5 : Fin 11)), ((6 : Fin 11), (7 : Fin 11)), ((6 : Fin 11), (8 : Fin 11)), ((7 : Fin 11), (0 : Fin 11)), ((7 : Fin 11), (3 : Fin 11)), ((7 : Fin 11), (4 : Fin 11)), ((7 : Fin 11), (5 : Fin 11)), ((7 : Fin 11), (6 : Fin 11)), ((7 : Fin 11), (8 : Fin 11)), ((7 : Fin 11), (9 : Fin 11)), ((7 : Fin 11), (10 : Fin 11)), ((8 : Fin 11), (0 : Fin 11)), ((8 : Fin 11), (1 : Fin 11)), ((8 : Fin 11), (2 : Fin 11)), ((8 : Fin 11), (5 : Fin 11)), ((8 : Fin 11), (6 : Fin 11)), ((8 : Fin 11), (7 : Fin 11)), ((8 : Fin 11), (10 : Fin 11)), ((9 : Fin 11), (0 : Fin 11)), ((9 : Fin 11), (1 : Fin 11)), ((9 : Fin 11), (2 : Fin 11)), ((9 : Fin 11), (3 : Fin 11)), ((9 : Fin 11), (5 : Fin 11)), ((9 : Fin 11), (7 : Fin 11)), ((10 : Fin 11), (0 : Fin 11)), ((10 : Fin 11), (1 : Fin 11)), ((10 : Fin 11), (2 : Fin 11)), ((10 : Fin 11), (3 : Fin 11)), ((10 : Fin 11), (4 : Fin 11)), ((10 : Fin 11), (7 : Fin 11)), ((10 : Fin 11), (8 : Fin 11))]

theorem base0_0371_unknowns : base0_0371.unknownList = base0_0371_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0371_leaf : List (Row 11 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 3 4), 1), (.pos (.paircap 5 6), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleInnerFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {2, 3} [0, 3, 4, 8]), 1),
    (.pos (.innerFloor {2, 3} [0, 3, 4, 8]), 1), (.pos (.floor {4, 5} [0, 5, 6, 10]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 1),
    (.pos (.impossibleFloor {0, 1, 2, 3} [0, 1, 2, 3, 4, 7, 8]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 2), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0371_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [281], [1121], [], [], [], [], []]

/-- The masks are those of the entries. -/
theorem base0_0371_leafM_ok : base0_0371_leafM = base0_0371_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0371_plainE : base0_0371.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0371_inj : Function.Injective base0_0371.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0371_ok : Leaf.okPart base0_0371 [] base0_0371_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0371_chunk0 : Leaf.unkPartM base0_0371_leaf base0_0371_leafM (List.take 32 base0_0371_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0371_chunk1 : Leaf.unkPartM base0_0371_leaf base0_0371_leafM (List.take 32 (List.drop 32 base0_0371_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0371_chunk2 : Leaf.unkPartM base0_0371_leaf base0_0371_leafM (List.take 32 (List.drop 64 base0_0371_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0371_rest : Leaf.restPart base0_0371 base0_0371_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0371_checked : Leaf.check base0_0371 [] base0_0371_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0371) (ok := base0_0371_leaf) (chunks := [(List.take 32 base0_0371_U), (List.take 32 (List.drop 32 base0_0371_U)), (List.take 32 (List.drop 64 base0_0371_U))]) base0_0371_ok rfl ?_ base0_0371_leafM_ok ?_ base0_0371_rest
  · rw [base0_0371_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0371_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0371_chunk1
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0371_chunk2

/-- The labels, the sizes of their classes and the ordered edge total of
representative 372. A private group that is empty is not listed. -/
def base0_0372 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 3}, {2, 4}, {3, 5}, {4, 5}],
   [8, 4, 4, 3, 2, 2, 1, 2, 2, 1, 2, 3], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0372_nz : NeZero base0_0372.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0372_U : List (Fin base0_0372.n × Fin base0_0372.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((1 : Fin 12), (11 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (8 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((2 : Fin 12), (11 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (11 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (9 : Fin 12)), ((4 : Fin 12), (11 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (10 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (8 : Fin 12)), ((6 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (10 : Fin 12)), ((7 : Fin 12), (11 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (2 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (6 : Fin 12)), ((8 : Fin 12), (7 : Fin 12)), ((8 : Fin 12), (11 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (4 : Fin 12)), ((9 : Fin 12), (6 : Fin 12)), ((9 : Fin 12), (7 : Fin 12)), ((9 : Fin 12), (10 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (5 : Fin 12)), ((10 : Fin 12), (7 : Fin 12)), ((10 : Fin 12), (9 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (1 : Fin 12)), ((11 : Fin 12), (2 : Fin 12)), ((11 : Fin 12), (3 : Fin 12)), ((11 : Fin 12), (4 : Fin 12)), ((11 : Fin 12), (7 : Fin 12)), ((11 : Fin 12), (8 : Fin 12))]

theorem base0_0372_unknowns : base0_0372.unknownList = base0_0372_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0372_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 3), 1), (.pos (.paircap 5 6), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.impossibleInnerFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {0, 2} [0, 1, 3]), 1),
    (.pos (.floor {2, 3} [0, 3, 4, 8]), 1), (.pos (.floor {2, 4} [0, 3, 5, 9]), 1), (.pos (.floor {4, 5} [0, 5, 6, 11]), 1),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 2), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 2),
    (.pos (.nosilent 0 7 1 2), 2), (.pos (.sees 0 3 [4, 8, 10]), 1), (.pos (.sees 0 5 [6, 10, 11]), 1),
    (.pos (.sees 3 1 [2, 7]), 1), (.pos (.sees 3 5 [6, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0372_leafM : List (List ℕ) :=
  [[], [], [], [], [], [11], [281], [553], [2145], [], [], [], [], [1296], [3136], [132], [3136]]

/-- The masks are those of the entries. -/
theorem base0_0372_leafM_ok : base0_0372_leafM = base0_0372_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0372_plainE : base0_0372.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0372_inj : Function.Injective base0_0372.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0372_ok : Leaf.okPart base0_0372 [] base0_0372_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0372_chunk0 : Leaf.unkPartM base0_0372_leaf base0_0372_leafM (List.take 32 base0_0372_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0372_chunk1 : Leaf.unkPartM base0_0372_leaf base0_0372_leafM (List.take 32 (List.drop 32 base0_0372_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0372_chunk2 : Leaf.unkPartM base0_0372_leaf base0_0372_leafM (List.take 32 (List.drop 64 base0_0372_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0372_chunk3 : Leaf.unkPartM base0_0372_leaf base0_0372_leafM (List.take 32 (List.drop 96 base0_0372_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0372_rest : Leaf.restPart base0_0372 base0_0372_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0372_checked : Leaf.check base0_0372 [] base0_0372_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0372) (ok := base0_0372_leaf) (chunks := [(List.take 32 base0_0372_U), (List.take 32 (List.drop 32 base0_0372_U)), (List.take 32 (List.drop 64 base0_0372_U)), (List.take 32 (List.drop 96 base0_0372_U))]) base0_0372_ok rfl ?_ base0_0372_leafM_ok ?_ base0_0372_rest
  · rw [base0_0372_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0372_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0372_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0372_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0372_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 373. A private group that is empty is not listed. -/
def base0_0373 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 3}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 4, 3, 2, 2, 1, 2, 2, 1, 1, 1, 3], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0373_nz : NeZero base0_0373.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0373_U : List (Fin base0_0373.n × Fin base0_0373.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (8 : Fin 13))]

theorem base0_0373_unknowns : base0_0373.unknownList = base0_0373_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0373_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 5 6), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleInnerFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.floor {4, 5} [0, 5, 6, 12]), 1),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.sees 0 3 [4, 8, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0373_leafM : List (List ℕ) :=
  [[], [], [9], [], [], [4193], [], [], [], [], [3344]]

/-- The masks are those of the entries. -/
theorem base0_0373_leafM_ok : base0_0373_leafM = base0_0373_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0373_plainE : base0_0373.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0373_inj : Function.Injective base0_0373.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0373_ok : Leaf.okPart base0_0373 [] base0_0373_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0373_chunk0 : Leaf.unkPartM base0_0373_leaf base0_0373_leafM (List.take 32 base0_0373_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0373_chunk1 : Leaf.unkPartM base0_0373_leaf base0_0373_leafM (List.take 32 (List.drop 32 base0_0373_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0373_chunk2 : Leaf.unkPartM base0_0373_leaf base0_0373_leafM (List.take 32 (List.drop 64 base0_0373_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0373_chunk3 : Leaf.unkPartM base0_0373_leaf base0_0373_leafM (List.take 32 (List.drop 96 base0_0373_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0373_rest : Leaf.restPart base0_0373 base0_0373_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0373_checked : Leaf.check base0_0373 [] base0_0373_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0373) (ok := base0_0373_leaf) (chunks := [(List.take 32 base0_0373_U), (List.take 32 (List.drop 32 base0_0373_U)), (List.take 32 (List.drop 64 base0_0373_U)), (List.take 32 (List.drop 96 base0_0373_U))]) base0_0373_ok rfl ?_ base0_0373_leafM_ok ?_ base0_0373_rest
  · rw [base0_0373_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0373_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0373_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0373_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0373_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 374. A private group that is empty is not listed. -/
def base0_0374 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 3}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 4, 3, 2, 2, 1, 2, 1, 1, 1, 1, 2, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0374_nz : NeZero base0_0374.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0374_U : List (Fin base0_0374.n × Fin base0_0374.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base0_0374_unknowns : base0_0374.unknownList = base0_0374_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0374_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 3), 1), (.pos (.cap 4), 1),
    (.pos (.cap 5), 1), (.pos (.cap 6), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2),
    (.pos (.impossibleInnerFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 2), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 8, 9, 11]), 1),
    (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 8, 10, 12]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 9, 10, 13]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 11, 12, 13]), 1),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 2), (.pos (.nosilent 0 7 1 2), 2),
    (.pos (.pair 1 3 (none : Option (Fin 14))), 1), (.pos (.pair 2 4 (none : Option (Fin 14))), 1), (.pos (.pair 2 5 (none : Option (Fin 14))), 1),
    (.pos (.sees 3 1 [2, 7]), 1), (.pos (.sees 4 0 [1, 7]), 1), (.pos (.sees 5 0 [1, 7]), 1),
    (.pos (.sees 6 0 [1, 7]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0374_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [2873], [5465], [9833], [14449], [], [], [], [], [], [], [132], [130], [130], [130]]

/-- The masks are those of the entries. -/
theorem base0_0374_leafM_ok : base0_0374_leafM = base0_0374_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0374_plainE : base0_0374.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0374_inj : Function.Injective base0_0374.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0374_ok : Leaf.okPart base0_0374 [] base0_0374_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0374_chunk0 : Leaf.unkPartM base0_0374_leaf base0_0374_leafM (List.take 32 base0_0374_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0374_chunk1 : Leaf.unkPartM base0_0374_leaf base0_0374_leafM (List.take 32 (List.drop 32 base0_0374_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0374_chunk2 : Leaf.unkPartM base0_0374_leaf base0_0374_leafM (List.take 32 (List.drop 64 base0_0374_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0374_chunk3 : Leaf.unkPartM base0_0374_leaf base0_0374_leafM (List.take 32 (List.drop 96 base0_0374_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0374_chunk4 : Leaf.unkPartM base0_0374_leaf base0_0374_leafM (List.take 32 (List.drop 128 base0_0374_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0374_rest : Leaf.restPart base0_0374 base0_0374_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0374_checked : Leaf.check base0_0374 [] base0_0374_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0374) (ok := base0_0374_leaf) (chunks := [(List.take 32 base0_0374_U), (List.take 32 (List.drop 32 base0_0374_U)), (List.take 32 (List.drop 64 base0_0374_U)), (List.take 32 (List.drop 96 base0_0374_U)), (List.take 32 (List.drop 128 base0_0374_U))]) base0_0374_ok rfl ?_ base0_0374_leafM_ok ?_ base0_0374_rest
  · rw [base0_0374_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0374_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0374_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0374_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0374_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0374_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 375. A private group that is empty is not listed. -/
def base0_0375 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 3}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 4, 3, 2, 2, 1, 2, 1, 2, 2, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0375_nz : NeZero base0_0375.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0375_U : List (Fin base0_0375.n × Fin base0_0375.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (8 : Fin 13))]

theorem base0_0375_unknowns : base0_0375.unknownList = base0_0375_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0375_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 4 5), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleInnerFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.floor {3, 4} [0, 4, 5, 10]), 1),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.sees 0 5 [6, 9, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0375_leafM : List (List ℕ) :=
  [[], [], [9], [], [], [1073], [], [], [], [], [6720]]

/-- The masks are those of the entries. -/
theorem base0_0375_leafM_ok : base0_0375_leafM = base0_0375_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0375_plainE : base0_0375.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0375_inj : Function.Injective base0_0375.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0375_ok : Leaf.okPart base0_0375 [] base0_0375_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0375_chunk0 : Leaf.unkPartM base0_0375_leaf base0_0375_leafM (List.take 32 base0_0375_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0375_chunk1 : Leaf.unkPartM base0_0375_leaf base0_0375_leafM (List.take 32 (List.drop 32 base0_0375_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0375_chunk2 : Leaf.unkPartM base0_0375_leaf base0_0375_leafM (List.take 32 (List.drop 64 base0_0375_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0375_chunk3 : Leaf.unkPartM base0_0375_leaf base0_0375_leafM (List.take 32 (List.drop 96 base0_0375_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0375_rest : Leaf.restPart base0_0375 base0_0375_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0375_checked : Leaf.check base0_0375 [] base0_0375_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0375) (ok := base0_0375_leaf) (chunks := [(List.take 32 base0_0375_U), (List.take 32 (List.drop 32 base0_0375_U)), (List.take 32 (List.drop 64 base0_0375_U)), (List.take 32 (List.drop 96 base0_0375_U))]) base0_0375_ok rfl ?_ base0_0375_leafM_ok ?_ base0_0375_rest
  · rw [base0_0375_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0375_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0375_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0375_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0375_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 376. A private group that is empty is not listed. -/
def base0_0376 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 4, 3, 2, 2, 1, 2, 3, 3, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0376_nz : NeZero base0_0376.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0376_U : List (Fin base0_0376.n × Fin base0_0376.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((1 : Fin 12), (11 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (8 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((2 : Fin 12), (11 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (9 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (11 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (8 : Fin 12)), ((4 : Fin 12), (11 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (10 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (10 : Fin 12)), ((7 : Fin 12), (11 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (2 : Fin 12)), ((8 : Fin 12), (4 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (7 : Fin 12)), ((8 : Fin 12), (9 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (3 : Fin 12)), ((9 : Fin 12), (6 : Fin 12)), ((9 : Fin 12), (7 : Fin 12)), ((9 : Fin 12), (8 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (5 : Fin 12)), ((10 : Fin 12), (7 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (1 : Fin 12)), ((11 : Fin 12), (2 : Fin 12)), ((11 : Fin 12), (3 : Fin 12)), ((11 : Fin 12), (4 : Fin 12)), ((11 : Fin 12), (7 : Fin 12))]

theorem base0_0376_unknowns : base0_0376.unknownList = base0_0376_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0376_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 3 6), 1), (.pos (.paircap 4 5), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleInnerFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.floor {2, 5} [0, 3, 6, 8]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 9]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 2), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0376_leafM : List (List ℕ) :=
  [[], [], [], [], [], [329], [561], [], [], [], []]

/-- The masks are those of the entries. -/
theorem base0_0376_leafM_ok : base0_0376_leafM = base0_0376_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0376_plainE : base0_0376.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0376_inj : Function.Injective base0_0376.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0376_ok : Leaf.okPart base0_0376 [] base0_0376_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0376_chunk0 : Leaf.unkPartM base0_0376_leaf base0_0376_leafM (List.take 32 base0_0376_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0376_chunk1 : Leaf.unkPartM base0_0376_leaf base0_0376_leafM (List.take 32 (List.drop 32 base0_0376_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0376_chunk2 : Leaf.unkPartM base0_0376_leaf base0_0376_leafM (List.take 32 (List.drop 64 base0_0376_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0376_chunk3 : Leaf.unkPartM base0_0376_leaf base0_0376_leafM (List.take 32 (List.drop 96 base0_0376_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0376_rest : Leaf.restPart base0_0376 base0_0376_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0376_checked : Leaf.check base0_0376 [] base0_0376_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0376) (ok := base0_0376_leaf) (chunks := [(List.take 32 base0_0376_U), (List.take 32 (List.drop 32 base0_0376_U)), (List.take 32 (List.drop 64 base0_0376_U)), (List.take 32 (List.drop 96 base0_0376_U))]) base0_0376_ok rfl ?_ base0_0376_leafM_ok ?_ base0_0376_rest
  · rw [base0_0376_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0376_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0376_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0376_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0376_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 377. A private group that is empty is not listed. -/
def base0_0377 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 2}, {2, 3}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 2, 3], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0377_nz : NeZero base0_0377.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0377_U : List (Fin base0_0377.n × Fin base0_0377.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (10 : Fin 14))]

theorem base0_0377_unknowns : base0_0377.unknownList = base0_0377_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0377_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 5 6), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 8]), 1), (.pos (.impossibleFloor {1, 2} [0, 2, 3, 9]), 1),
    (.pos (.floor {4, 5} [0, 5, 6, 13]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 8, 9]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 1 3), 1),
    (.pos (.nosilent 0 9 2 3), 1), (.pos (.sees 0 3 [4, 10, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0377_leafM : List (List ℕ) :=
  [[], [], [9], [], [], [], [8289], [], [], [], [], [], [], [7184]]

/-- The masks are those of the entries. -/
theorem base0_0377_leafM_ok : base0_0377_leafM = base0_0377_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0377_plainE : base0_0377.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0377_inj : Function.Injective base0_0377.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0377_ok : Leaf.okPart base0_0377 [] base0_0377_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0377_chunk0 : Leaf.unkPartM base0_0377_leaf base0_0377_leafM (List.take 32 base0_0377_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0377_chunk1 : Leaf.unkPartM base0_0377_leaf base0_0377_leafM (List.take 32 (List.drop 32 base0_0377_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0377_chunk2 : Leaf.unkPartM base0_0377_leaf base0_0377_leafM (List.take 32 (List.drop 64 base0_0377_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0377_chunk3 : Leaf.unkPartM base0_0377_leaf base0_0377_leafM (List.take 32 (List.drop 96 base0_0377_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0377_chunk4 : Leaf.unkPartM base0_0377_leaf base0_0377_leafM (List.take 32 (List.drop 128 base0_0377_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0377_rest : Leaf.restPart base0_0377 base0_0377_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0377_checked : Leaf.check base0_0377 [] base0_0377_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0377) (ok := base0_0377_leaf) (chunks := [(List.take 32 base0_0377_U), (List.take 32 (List.drop 32 base0_0377_U)), (List.take 32 (List.drop 64 base0_0377_U)), (List.take 32 (List.drop 96 base0_0377_U)), (List.take 32 (List.drop 128 base0_0377_U))]) base0_0377_ok rfl ?_ base0_0377_leafM_ok ?_ base0_0377_rest
  · rw [base0_0377_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0377_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0377_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0377_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0377_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0377_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 378. A private group that is empty is not listed. -/
def base0_0378 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 2}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0378_nz : NeZero base0_0378.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0378_U : List (Fin base0_0378.n × Fin base0_0378.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base0_0378_unknowns : base0_0378.unknownList = base0_0378_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0378_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 4 5), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 8]), 1), (.pos (.impossibleFloor {1, 2} [0, 2, 3, 9]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 11]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 8, 9]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 1 3), 1),
    (.pos (.nosilent 0 9 2 3), 1), (.pos (.sees 0 5 [6, 10, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0378_leafM : List (List ℕ) :=
  [[], [], [9], [], [], [], [2097], [], [], [], [], [], [], [13376]]

/-- The masks are those of the entries. -/
theorem base0_0378_leafM_ok : base0_0378_leafM = base0_0378_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0378_plainE : base0_0378.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0378_inj : Function.Injective base0_0378.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0378_ok : Leaf.okPart base0_0378 [] base0_0378_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0378_chunk0 : Leaf.unkPartM base0_0378_leaf base0_0378_leafM (List.take 32 base0_0378_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0378_chunk1 : Leaf.unkPartM base0_0378_leaf base0_0378_leafM (List.take 32 (List.drop 32 base0_0378_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0378_chunk2 : Leaf.unkPartM base0_0378_leaf base0_0378_leafM (List.take 32 (List.drop 64 base0_0378_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0378_chunk3 : Leaf.unkPartM base0_0378_leaf base0_0378_leafM (List.take 32 (List.drop 96 base0_0378_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0378_chunk4 : Leaf.unkPartM base0_0378_leaf base0_0378_leafM (List.take 32 (List.drop 128 base0_0378_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0378_rest : Leaf.restPart base0_0378 base0_0378_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0378_checked : Leaf.check base0_0378 [] base0_0378_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0378) (ok := base0_0378_leaf) (chunks := [(List.take 32 base0_0378_U), (List.take 32 (List.drop 32 base0_0378_U)), (List.take 32 (List.drop 64 base0_0378_U)), (List.take 32 (List.drop 96 base0_0378_U)), (List.take 32 (List.drop 128 base0_0378_U))]) base0_0378_ok rfl ?_ base0_0378_leafM_ok ?_ base0_0378_rest
  · rw [base0_0378_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0378_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0378_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0378_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0378_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0378_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 379. A private group that is empty is not listed. -/
def base0_0379 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {2, 3}, {3, 5}, {4, 5}],
   [8, 4, 4, 3, 2, 2, 1, 1, 1, 1, 2, 1, 4], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0379_nz : NeZero base0_0379.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0379_U : List (Fin base0_0379.n × Fin base0_0379.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (12 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (10 : Fin 13))]

theorem base0_0379_unknowns : base0_0379.unknownList = base0_0379_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0379_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 5 6), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 8]), 1), (.pos (.floor {4, 5} [0, 5, 6, 12]), 1),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 1), (.pos (.impossibleFloor {0, 1, 2, 3} [0, 1, 2, 3, 4, 7, 8, 9, 10]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 1 3), 1),
    (.pos (.sees 0 3 [4, 9, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0379_leafM : List (List ℕ) :=
  [[], [], [9], [], [], [4193], [], [], [], [], [], [], [3600]]

/-- The masks are those of the entries. -/
theorem base0_0379_leafM_ok : base0_0379_leafM = base0_0379_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0379_plainE : base0_0379.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0379_inj : Function.Injective base0_0379.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0379_ok : Leaf.okPart base0_0379 [] base0_0379_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0379_chunk0 : Leaf.unkPartM base0_0379_leaf base0_0379_leafM (List.take 32 base0_0379_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0379_chunk1 : Leaf.unkPartM base0_0379_leaf base0_0379_leafM (List.take 32 (List.drop 32 base0_0379_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0379_chunk2 : Leaf.unkPartM base0_0379_leaf base0_0379_leafM (List.take 32 (List.drop 64 base0_0379_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0379_chunk3 : Leaf.unkPartM base0_0379_leaf base0_0379_leafM (List.take 32 (List.drop 96 base0_0379_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0379_rest : Leaf.restPart base0_0379 base0_0379_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0379_checked : Leaf.check base0_0379 [] base0_0379_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0379) (ok := base0_0379_leaf) (chunks := [(List.take 32 base0_0379_U), (List.take 32 (List.drop 32 base0_0379_U)), (List.take 32 (List.drop 64 base0_0379_U)), (List.take 32 (List.drop 96 base0_0379_U))]) base0_0379_ok rfl ?_ base0_0379_leafM_ok ?_ base0_0379_rest
  · rw [base0_0379_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0379_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0379_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0379_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0379_chunk3

end Erdos151
