import MathProofs.Erdos151.RamseyClassFast

/-! Representatives 240 to 259 of the count triple (8, 16, 36) at 131 edges.
Every representative is a configuration with one leaf whose certificate the kernel
checks in parts: the entries, the unknowns in chunks (by the values of their positions and
the bit masks of their lists), and the remaining conditions. The unknowns are listed once;
the chunks are cuts of that list. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
representative 240. A private group that is empty is not listed. -/
def base0_0240 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 5}, {1, 2}, {1, 5}, {2, 3}, {3, 4}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 2, 1, 3], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0240_nz : NeZero base0_0240.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0240_U : List (Fin base0_0240.n × Fin base0_0240.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((11 : Fin 14), (13 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (11 : Fin 14))]

theorem base0_0240_unknowns : base0_0240.unknownList = base0_0240_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0240_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 7), (.pos (.cap 1), 2), (.pos (.cap 2), 2),
    (.pos (.cap 3), 2), (.pos (.cap 4), 4), (.pos (.cap 5), 2),
    (.pos (.cap 6), 2), (.pos (.paircap 6 12), 2), (.pos (.paircap 8 12), 2),
    (.pos (.paircap 10 12), 2), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 7), (.pos (.impossibleFloor {2, 3} [0, 3, 4, 11]), 7),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 9]), 2), (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7, 8, 10]), 2), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 11]), 2),
    (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9, 11]), 2), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 11, 12]), 2), (.pos (.floor {0, 3, 4, 5} [0, 1, 4, 5, 6, 8, 12, 13]), 2),
    (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 10, 12, 13]), 2), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1), (.pos (.contact 0 4), 1), (.pos (.contact 0 5), 3),
    (.pos (.nosilent 0 7 1 2), 3), (.pos (.pair 1 5 (none : Option (Fin 14))), 2), (.pos (.nosilent 0 9 2 3), 3),
    (.pos (.nosilent 0 11 3 4), 1), (.pos (.sees 0 5 [6, 8, 10, 13]), 3), (.pos (.sees 3 5 [6, 8, 10, 13]), 2),
    (.pos (.sees 4 0 [1, 7, 8]), 2), (.pos (.sees 4 1 [2, 7, 9, 10]), 2), (.pos (.sees 6 2 [3, 9, 11]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0240_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [655], [1479], [2075], [2589], [6201], [12659], [13429], [], [], [], [], [], [], [], [], [], [9536], [9536], [386], [1668], [2568]]

/-- The masks are those of the entries. -/
theorem base0_0240_leafM_ok : base0_0240_leafM = base0_0240_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0240_plainE : base0_0240.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0240_inj : Function.Injective base0_0240.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0240_ok : Leaf.okPart base0_0240 [] base0_0240_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0240_chunk0 : Leaf.unkPartM base0_0240_leaf base0_0240_leafM (List.take 32 base0_0240_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0240_chunk1 : Leaf.unkPartM base0_0240_leaf base0_0240_leafM (List.take 32 (List.drop 32 base0_0240_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0240_chunk2 : Leaf.unkPartM base0_0240_leaf base0_0240_leafM (List.take 32 (List.drop 64 base0_0240_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0240_chunk3 : Leaf.unkPartM base0_0240_leaf base0_0240_leafM (List.take 32 (List.drop 96 base0_0240_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0240_chunk4 : Leaf.unkPartM base0_0240_leaf base0_0240_leafM (List.take 32 (List.drop 128 base0_0240_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0240_rest : Leaf.restPart base0_0240 base0_0240_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0240_checked : Leaf.check base0_0240 [] base0_0240_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0240) (ok := base0_0240_leaf) (chunks := [(List.take 32 base0_0240_U), (List.take 32 (List.drop 32 base0_0240_U)), (List.take 32 (List.drop 64 base0_0240_U)), (List.take 32 (List.drop 96 base0_0240_U)), (List.take 32 (List.drop 128 base0_0240_U))]) base0_0240_ok rfl ?_ base0_0240_leafM_ok ?_ base0_0240_rest
  · rw [base0_0240_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0240_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0240_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0240_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0240_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0240_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 241. A private group that is empty is not listed. -/
def base0_0241 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 5}, {1, 2}, {1, 5}, {2, 3}, {2, 4}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0241_nz : NeZero base0_0241.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0241_U : List (Fin base0_0241.n × Fin base0_0241.n) :=
  [((0 : Fin 16), (0 : Fin 16)), ((0 : Fin 16), (1 : Fin 16)), ((0 : Fin 16), (2 : Fin 16)), ((0 : Fin 16), (3 : Fin 16)), ((0 : Fin 16), (4 : Fin 16)), ((0 : Fin 16), (5 : Fin 16)), ((0 : Fin 16), (6 : Fin 16)), ((0 : Fin 16), (7 : Fin 16)), ((0 : Fin 16), (8 : Fin 16)), ((0 : Fin 16), (9 : Fin 16)), ((0 : Fin 16), (10 : Fin 16)), ((0 : Fin 16), (11 : Fin 16)), ((0 : Fin 16), (12 : Fin 16)), ((0 : Fin 16), (13 : Fin 16)), ((0 : Fin 16), (14 : Fin 16)), ((0 : Fin 16), (15 : Fin 16)), ((1 : Fin 16), (0 : Fin 16)), ((1 : Fin 16), (2 : Fin 16)), ((1 : Fin 16), (3 : Fin 16)), ((1 : Fin 16), (4 : Fin 16)), ((1 : Fin 16), (5 : Fin 16)), ((1 : Fin 16), (6 : Fin 16)), ((1 : Fin 16), (9 : Fin 16)), ((1 : Fin 16), (10 : Fin 16)), ((1 : Fin 16), (11 : Fin 16)), ((1 : Fin 16), (12 : Fin 16)), ((1 : Fin 16), (13 : Fin 16)), ((1 : Fin 16), (14 : Fin 16)), ((1 : Fin 16), (15 : Fin 16)), ((2 : Fin 16), (0 : Fin 16)), ((2 : Fin 16), (1 : Fin 16)), ((2 : Fin 16), (3 : Fin 16)), ((2 : Fin 16), (4 : Fin 16)), ((2 : Fin 16), (5 : Fin 16)), ((2 : Fin 16), (6 : Fin 16)), ((2 : Fin 16), (8 : Fin 16)), ((2 : Fin 16), (11 : Fin 16)), ((2 : Fin 16), (12 : Fin 16)), ((2 : Fin 16), (13 : Fin 16)), ((2 : Fin 16), (14 : Fin 16)), ((2 : Fin 16), (15 : Fin 16)), ((3 : Fin 16), (0 : Fin 16)), ((3 : Fin 16), (1 : Fin 16)), ((3 : Fin 16), (2 : Fin 16)), ((3 : Fin 16), (4 : Fin 16)), ((3 : Fin 16), (5 : Fin 16)), ((3 : Fin 16), (6 : Fin 16)), ((3 : Fin 16), (7 : Fin 16)), ((3 : Fin 16), (8 : Fin 16)), ((3 : Fin 16), (10 : Fin 16)), ((3 : Fin 16), (13 : Fin 16)), ((3 : Fin 16), (14 : Fin 16)), ((3 : Fin 16), (15 : Fin 16)), ((4 : Fin 16), (0 : Fin 16)), ((4 : Fin 16), (1 : Fin 16)), ((4 : Fin 16), (2 : Fin 16)), ((4 : Fin 16), (3 : Fin 16)), ((4 : Fin 16), (5 : Fin 16)), ((4 : Fin 16), (6 : Fin 16)), ((4 : Fin 16), (7 : Fin 16)), ((4 : Fin 16), (8 : Fin 16)), ((4 : Fin 16), (9 : Fin 16)), ((4 : Fin 16), (10 : Fin 16)), ((4 : Fin 16), (12 : Fin 16)), ((4 : Fin 16), (15 : Fin 16)), ((5 : Fin 16), (0 : Fin 16)), ((5 : Fin 16), (1 : Fin 16)), ((5 : Fin 16), (2 : Fin 16)), ((5 : Fin 16), (3 : Fin 16)), ((5 : Fin 16), (4 : Fin 16)), ((5 : Fin 16), (6 : Fin 16)), ((5 : Fin 16), (7 : Fin 16)), ((5 : Fin 16), (8 : Fin 16)), ((5 : Fin 16), (9 : Fin 16)), ((5 : Fin 16), (10 : Fin 16)), ((5 : Fin 16), (11 : Fin 16)), ((5 : Fin 16), (14 : Fin 16)), ((6 : Fin 16), (0 : Fin 16)), ((6 : Fin 16), (1 : Fin 16)), ((6 : Fin 16), (2 : Fin 16)), ((6 : Fin 16), (3 : Fin 16)), ((6 : Fin 16), (4 : Fin 16)), ((6 : Fin 16), (5 : Fin 16)), ((6 : Fin 16), (7 : Fin 16)), ((6 : Fin 16), (9 : Fin 16)), ((6 : Fin 16), (11 : Fin 16)), ((6 : Fin 16), (12 : Fin 16)), ((6 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (0 : Fin 16)), ((7 : Fin 16), (3 : Fin 16)), ((7 : Fin 16), (4 : Fin 16)), ((7 : Fin 16), (5 : Fin 16)), ((7 : Fin 16), (6 : Fin 16)), ((7 : Fin 16), (11 : Fin 16)), ((7 : Fin 16), (12 : Fin 16)), ((7 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (14 : Fin 16)), ((7 : Fin 16), (15 : Fin 16)), ((8 : Fin 16), (0 : Fin 16)), ((8 : Fin 16), (2 : Fin 16)), ((8 : Fin 16), (3 : Fin 16)), ((8 : Fin 16), (4 : Fin 16)), ((8 : Fin 16), (5 : Fin 16)), ((8 : Fin 16), (9 : Fin 16)), ((8 : Fin 16), (11 : Fin 16)), ((8 : Fin 16), (12 : Fin 16)), ((8 : Fin 16), (13 : Fin 16)), ((9 : Fin 16), (0 : Fin 16)), ((9 : Fin 16), (1 : Fin 16)), ((9 : Fin 16), (4 : Fin 16)), ((9 : Fin 16), (5 : Fin 16)), ((9 : Fin 16), (6 : Fin 16)), ((9 : Fin 16), (8 : Fin 16)), ((9 : Fin 16), (13 : Fin 16)), ((9 : Fin 16), (14 : Fin 16)), ((9 : Fin 16), (15 : Fin 16)), ((10 : Fin 16), (0 : Fin 16)), ((10 : Fin 16), (1 : Fin 16)), ((10 : Fin 16), (3 : Fin 16)), ((10 : Fin 16), (4 : Fin 16)), ((10 : Fin 16), (5 : Fin 16)), ((10 : Fin 16), (11 : Fin 16)), ((10 : Fin 16), (12 : Fin 16)), ((10 : Fin 16), (13 : Fin 16)), ((11 : Fin 16), (0 : Fin 16)), ((11 : Fin 16), (1 : Fin 16)), ((11 : Fin 16), (2 : Fin 16)), ((11 : Fin 16), (5 : Fin 16)), ((11 : Fin 16), (6 : Fin 16)), ((11 : Fin 16), (7 : Fin 16)), ((11 : Fin 16), (8 : Fin 16)), ((11 : Fin 16), (10 : Fin 16)), ((11 : Fin 16), (15 : Fin 16)), ((12 : Fin 16), (0 : Fin 16)), ((12 : Fin 16), (1 : Fin 16)), ((12 : Fin 16), (2 : Fin 16)), ((12 : Fin 16), (4 : Fin 16)), ((12 : Fin 16), (6 : Fin 16)), ((12 : Fin 16), (7 : Fin 16)), ((12 : Fin 16), (8 : Fin 16)), ((12 : Fin 16), (10 : Fin 16)), ((12 : Fin 16), (14 : Fin 16)), ((13 : Fin 16), (0 : Fin 16)), ((13 : Fin 16), (1 : Fin 16)), ((13 : Fin 16), (2 : Fin 16)), ((13 : Fin 16), (3 : Fin 16)), ((13 : Fin 16), (6 : Fin 16)), ((13 : Fin 16), (7 : Fin 16)), ((13 : Fin 16), (8 : Fin 16)), ((13 : Fin 16), (9 : Fin 16)), ((13 : Fin 16), (10 : Fin 16)), ((14 : Fin 16), (0 : Fin 16)), ((14 : Fin 16), (1 : Fin 16)), ((14 : Fin 16), (2 : Fin 16)), ((14 : Fin 16), (3 : Fin 16)), ((14 : Fin 16), (5 : Fin 16)), ((14 : Fin 16), (7 : Fin 16)), ((14 : Fin 16), (9 : Fin 16)), ((14 : Fin 16), (12 : Fin 16)), ((15 : Fin 16), (0 : Fin 16)), ((15 : Fin 16), (1 : Fin 16)), ((15 : Fin 16), (2 : Fin 16)), ((15 : Fin 16), (3 : Fin 16)), ((15 : Fin 16), (4 : Fin 16)), ((15 : Fin 16), (7 : Fin 16)), ((15 : Fin 16), (9 : Fin 16)), ((15 : Fin 16), (11 : Fin 16))]

theorem base0_0241_unknowns : base0_0241.unknownList = base0_0241_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0241_leaf : List (Row 16 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 3), 1), (.pos (.floor {1} [0, 2]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {1, 2} [0, 2, 3, 9]), 1), (.pos (.floor {2, 3} [0, 3, 4, 11]), 1),
    (.pos (.floor {2, 4} [0, 3, 5, 12]), 1), (.pos (.contact 0 1), 2), (.pos (.contact 0 4), 1),
    (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 2), (.pos (.pair 1 3 (none : Option (Fin 16))), 1),
    (.pos (.nosilent 0 9 2 3), 1), (.pos (.nosilent 0 11 3 4), 1), (.pos (.sees 0 5 [6, 8, 10, 14, 15]), 2),
    (.pos (.sees 3 5 [6, 8, 10, 14, 15]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0241_leafM : List (List ℕ) :=
  [[], [], [5], [], [525], [2073], [4137], [], [], [], [], [], [], [], [50496], [50496]]

/-- The masks are those of the entries. -/
theorem base0_0241_leafM_ok : base0_0241_leafM = base0_0241_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0241_plainE : base0_0241.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0241_inj : Function.Injective base0_0241.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0241_ok : Leaf.okPart base0_0241 [] base0_0241_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0241_chunk0 : Leaf.unkPartM base0_0241_leaf base0_0241_leafM (List.take 32 base0_0241_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0241_chunk1 : Leaf.unkPartM base0_0241_leaf base0_0241_leafM (List.take 32 (List.drop 32 base0_0241_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0241_chunk2 : Leaf.unkPartM base0_0241_leaf base0_0241_leafM (List.take 32 (List.drop 64 base0_0241_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0241_chunk3 : Leaf.unkPartM base0_0241_leaf base0_0241_leafM (List.take 32 (List.drop 96 base0_0241_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0241_chunk4 : Leaf.unkPartM base0_0241_leaf base0_0241_leafM (List.take 32 (List.drop 128 base0_0241_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 5. -/
theorem base0_0241_chunk5 : Leaf.unkPartM base0_0241_leaf base0_0241_leafM (List.take 32 (List.drop 160 base0_0241_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0241_rest : Leaf.restPart base0_0241 base0_0241_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0241_checked : Leaf.check base0_0241 [] base0_0241_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0241) (ok := base0_0241_leaf) (chunks := [(List.take 32 base0_0241_U), (List.take 32 (List.drop 32 base0_0241_U)), (List.take 32 (List.drop 64 base0_0241_U)), (List.take 32 (List.drop 96 base0_0241_U)), (List.take 32 (List.drop 128 base0_0241_U)), (List.take 32 (List.drop 160 base0_0241_U))]) base0_0241_ok rfl ?_ base0_0241_leafM_ok ?_ base0_0241_rest
  · rw [base0_0241_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0241_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0241_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0241_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0241_chunk3
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0241_chunk4
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0241_chunk5

/-- The labels, the sizes of their classes and the ordered edge total of
representative 242. A private group that is empty is not listed. -/
def base0_0242 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 5}, {1, 2}, {1, 5}, {2, 3}, {2, 5}, {3, 4}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0242_nz : NeZero base0_0242.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0242_U : List (Fin base0_0242.n × Fin base0_0242.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((11 : Fin 15), (14 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (13 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (6 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (12 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (11 : Fin 15))]

theorem base0_0242_unknowns : base0_0242.unknownList = base0_0242_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0242_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 4 5), 1), (.pos (.floor {1} [0, 2]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.floor {3, 4} [0, 4, 5, 13]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 9 2 3), 1),
    (.pos (.nosilent 0 11 3 4), 1), (.pos (.sees 0 5 [6, 8, 10, 12, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0242_leafM : List (List ℕ) :=
  [[], [], [5], [], [8241], [], [], [], [], [], [21824]]

/-- The masks are those of the entries. -/
theorem base0_0242_leafM_ok : base0_0242_leafM = base0_0242_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0242_plainE : base0_0242.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0242_inj : Function.Injective base0_0242.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0242_ok : Leaf.okPart base0_0242 [] base0_0242_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0242_chunk0 : Leaf.unkPartM base0_0242_leaf base0_0242_leafM (List.take 32 base0_0242_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0242_chunk1 : Leaf.unkPartM base0_0242_leaf base0_0242_leafM (List.take 32 (List.drop 32 base0_0242_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0242_chunk2 : Leaf.unkPartM base0_0242_leaf base0_0242_leafM (List.take 32 (List.drop 64 base0_0242_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0242_chunk3 : Leaf.unkPartM base0_0242_leaf base0_0242_leafM (List.take 32 (List.drop 96 base0_0242_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0242_chunk4 : Leaf.unkPartM base0_0242_leaf base0_0242_leafM (List.take 32 (List.drop 128 base0_0242_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0242_rest : Leaf.restPart base0_0242 base0_0242_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0242_checked : Leaf.check base0_0242 [] base0_0242_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0242) (ok := base0_0242_leaf) (chunks := [(List.take 32 base0_0242_U), (List.take 32 (List.drop 32 base0_0242_U)), (List.take 32 (List.drop 64 base0_0242_U)), (List.take 32 (List.drop 96 base0_0242_U)), (List.take 32 (List.drop 128 base0_0242_U))]) base0_0242_ok rfl ?_ base0_0242_leafM_ok ?_ base0_0242_rest
  · rw [base0_0242_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0242_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0242_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0242_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0242_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0242_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 243. A private group that is empty is not listed. -/
def base0_0243 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 5}, {1, 2}, {1, 5}, {2, 4}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 2, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0243_nz : NeZero base0_0243.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0243_U : List (Fin base0_0243.n × Fin base0_0243.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((11 : Fin 15), (13 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (6 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (11 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (9 : Fin 15))]

theorem base0_0243_unknowns : base0_0243.unknownList = base0_0243_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0243_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 5), 2), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2),
    (.pos (.floor {2, 4} [0, 3, 5, 11]), 2), (.pos (.floor {3, 4} [0, 4, 5, 12]), 2), (.pos (.contact 0 1), 2),
    (.pos (.contact 0 2), 2), (.pos (.nosilent 0 7 1 2), 2), (.pos (.pair 1 5 (none : Option (Fin 15))), 1),
    (.pos (.nosilent 0 9 2 3), 2), (.pos (.sees 0 5 [6, 8, 10, 13, 14]), 2), (.pos (.sees 5 0 [1, 7, 8]), 1),
    (.pos (.sees 5 1 [2, 7, 9, 10]), 1), (.pos (.sees 5 5 [6, 8, 10, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0243_leafM : List (List ℕ) :=
  [[], [], [], [2089], [4145], [], [], [], [], [], [25920], [386], [1668], [25920]]

/-- The masks are those of the entries. -/
theorem base0_0243_leafM_ok : base0_0243_leafM = base0_0243_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0243_plainE : base0_0243.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0243_inj : Function.Injective base0_0243.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0243_ok : Leaf.okPart base0_0243 [] base0_0243_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0243_chunk0 : Leaf.unkPartM base0_0243_leaf base0_0243_leafM (List.take 32 base0_0243_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0243_chunk1 : Leaf.unkPartM base0_0243_leaf base0_0243_leafM (List.take 32 (List.drop 32 base0_0243_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0243_chunk2 : Leaf.unkPartM base0_0243_leaf base0_0243_leafM (List.take 32 (List.drop 64 base0_0243_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0243_chunk3 : Leaf.unkPartM base0_0243_leaf base0_0243_leafM (List.take 32 (List.drop 96 base0_0243_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0243_chunk4 : Leaf.unkPartM base0_0243_leaf base0_0243_leafM (List.take 32 (List.drop 128 base0_0243_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0243_rest : Leaf.restPart base0_0243 base0_0243_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0243_checked : Leaf.check base0_0243 [] base0_0243_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0243) (ok := base0_0243_leaf) (chunks := [(List.take 32 base0_0243_U), (List.take 32 (List.drop 32 base0_0243_U)), (List.take 32 (List.drop 64 base0_0243_U)), (List.take 32 (List.drop 96 base0_0243_U)), (List.take 32 (List.drop 128 base0_0243_U))]) base0_0243_ok rfl ?_ base0_0243_leafM_ok ?_ base0_0243_rest
  · rw [base0_0243_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0243_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0243_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0243_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0243_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0243_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 244. A private group that is empty is not listed. -/
def base0_0244 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 5}, {1, 2}, {1, 5}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0244_nz : NeZero base0_0244.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0244_U : List (Fin base0_0244.n × Fin base0_0244.n) :=
  [((0 : Fin 16), (0 : Fin 16)), ((0 : Fin 16), (1 : Fin 16)), ((0 : Fin 16), (2 : Fin 16)), ((0 : Fin 16), (3 : Fin 16)), ((0 : Fin 16), (4 : Fin 16)), ((0 : Fin 16), (5 : Fin 16)), ((0 : Fin 16), (6 : Fin 16)), ((0 : Fin 16), (7 : Fin 16)), ((0 : Fin 16), (8 : Fin 16)), ((0 : Fin 16), (9 : Fin 16)), ((0 : Fin 16), (10 : Fin 16)), ((0 : Fin 16), (11 : Fin 16)), ((0 : Fin 16), (12 : Fin 16)), ((0 : Fin 16), (13 : Fin 16)), ((0 : Fin 16), (14 : Fin 16)), ((0 : Fin 16), (15 : Fin 16)), ((1 : Fin 16), (0 : Fin 16)), ((1 : Fin 16), (2 : Fin 16)), ((1 : Fin 16), (3 : Fin 16)), ((1 : Fin 16), (4 : Fin 16)), ((1 : Fin 16), (5 : Fin 16)), ((1 : Fin 16), (6 : Fin 16)), ((1 : Fin 16), (9 : Fin 16)), ((1 : Fin 16), (10 : Fin 16)), ((1 : Fin 16), (11 : Fin 16)), ((1 : Fin 16), (12 : Fin 16)), ((1 : Fin 16), (13 : Fin 16)), ((1 : Fin 16), (14 : Fin 16)), ((1 : Fin 16), (15 : Fin 16)), ((2 : Fin 16), (0 : Fin 16)), ((2 : Fin 16), (1 : Fin 16)), ((2 : Fin 16), (3 : Fin 16)), ((2 : Fin 16), (4 : Fin 16)), ((2 : Fin 16), (5 : Fin 16)), ((2 : Fin 16), (6 : Fin 16)), ((2 : Fin 16), (8 : Fin 16)), ((2 : Fin 16), (11 : Fin 16)), ((2 : Fin 16), (12 : Fin 16)), ((2 : Fin 16), (13 : Fin 16)), ((2 : Fin 16), (14 : Fin 16)), ((2 : Fin 16), (15 : Fin 16)), ((3 : Fin 16), (0 : Fin 16)), ((3 : Fin 16), (1 : Fin 16)), ((3 : Fin 16), (2 : Fin 16)), ((3 : Fin 16), (4 : Fin 16)), ((3 : Fin 16), (5 : Fin 16)), ((3 : Fin 16), (6 : Fin 16)), ((3 : Fin 16), (7 : Fin 16)), ((3 : Fin 16), (8 : Fin 16)), ((3 : Fin 16), (10 : Fin 16)), ((3 : Fin 16), (13 : Fin 16)), ((3 : Fin 16), (14 : Fin 16)), ((3 : Fin 16), (15 : Fin 16)), ((4 : Fin 16), (0 : Fin 16)), ((4 : Fin 16), (1 : Fin 16)), ((4 : Fin 16), (2 : Fin 16)), ((4 : Fin 16), (3 : Fin 16)), ((4 : Fin 16), (5 : Fin 16)), ((4 : Fin 16), (6 : Fin 16)), ((4 : Fin 16), (7 : Fin 16)), ((4 : Fin 16), (8 : Fin 16)), ((4 : Fin 16), (9 : Fin 16)), ((4 : Fin 16), (10 : Fin 16)), ((4 : Fin 16), (11 : Fin 16)), ((4 : Fin 16), (12 : Fin 16)), ((4 : Fin 16), (15 : Fin 16)), ((5 : Fin 16), (0 : Fin 16)), ((5 : Fin 16), (1 : Fin 16)), ((5 : Fin 16), (2 : Fin 16)), ((5 : Fin 16), (3 : Fin 16)), ((5 : Fin 16), (4 : Fin 16)), ((5 : Fin 16), (6 : Fin 16)), ((5 : Fin 16), (7 : Fin 16)), ((5 : Fin 16), (8 : Fin 16)), ((5 : Fin 16), (9 : Fin 16)), ((5 : Fin 16), (10 : Fin 16)), ((5 : Fin 16), (12 : Fin 16)), ((5 : Fin 16), (14 : Fin 16)), ((6 : Fin 16), (0 : Fin 16)), ((6 : Fin 16), (1 : Fin 16)), ((6 : Fin 16), (2 : Fin 16)), ((6 : Fin 16), (3 : Fin 16)), ((6 : Fin 16), (4 : Fin 16)), ((6 : Fin 16), (5 : Fin 16)), ((6 : Fin 16), (7 : Fin 16)), ((6 : Fin 16), (9 : Fin 16)), ((6 : Fin 16), (11 : Fin 16)), ((6 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (0 : Fin 16)), ((7 : Fin 16), (3 : Fin 16)), ((7 : Fin 16), (4 : Fin 16)), ((7 : Fin 16), (5 : Fin 16)), ((7 : Fin 16), (6 : Fin 16)), ((7 : Fin 16), (11 : Fin 16)), ((7 : Fin 16), (12 : Fin 16)), ((7 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (14 : Fin 16)), ((7 : Fin 16), (15 : Fin 16)), ((8 : Fin 16), (0 : Fin 16)), ((8 : Fin 16), (2 : Fin 16)), ((8 : Fin 16), (3 : Fin 16)), ((8 : Fin 16), (4 : Fin 16)), ((8 : Fin 16), (5 : Fin 16)), ((8 : Fin 16), (9 : Fin 16)), ((8 : Fin 16), (11 : Fin 16)), ((8 : Fin 16), (13 : Fin 16)), ((9 : Fin 16), (0 : Fin 16)), ((9 : Fin 16), (1 : Fin 16)), ((9 : Fin 16), (4 : Fin 16)), ((9 : Fin 16), (5 : Fin 16)), ((9 : Fin 16), (6 : Fin 16)), ((9 : Fin 16), (8 : Fin 16)), ((9 : Fin 16), (13 : Fin 16)), ((9 : Fin 16), (14 : Fin 16)), ((9 : Fin 16), (15 : Fin 16)), ((10 : Fin 16), (0 : Fin 16)), ((10 : Fin 16), (1 : Fin 16)), ((10 : Fin 16), (3 : Fin 16)), ((10 : Fin 16), (4 : Fin 16)), ((10 : Fin 16), (5 : Fin 16)), ((10 : Fin 16), (11 : Fin 16)), ((10 : Fin 16), (13 : Fin 16)), ((11 : Fin 16), (0 : Fin 16)), ((11 : Fin 16), (1 : Fin 16)), ((11 : Fin 16), (2 : Fin 16)), ((11 : Fin 16), (4 : Fin 16)), ((11 : Fin 16), (6 : Fin 16)), ((11 : Fin 16), (7 : Fin 16)), ((11 : Fin 16), (8 : Fin 16)), ((11 : Fin 16), (10 : Fin 16)), ((11 : Fin 16), (14 : Fin 16)), ((12 : Fin 16), (0 : Fin 16)), ((12 : Fin 16), (1 : Fin 16)), ((12 : Fin 16), (2 : Fin 16)), ((12 : Fin 16), (4 : Fin 16)), ((12 : Fin 16), (5 : Fin 16)), ((12 : Fin 16), (7 : Fin 16)), ((12 : Fin 16), (13 : Fin 16)), ((13 : Fin 16), (0 : Fin 16)), ((13 : Fin 16), (1 : Fin 16)), ((13 : Fin 16), (2 : Fin 16)), ((13 : Fin 16), (3 : Fin 16)), ((13 : Fin 16), (6 : Fin 16)), ((13 : Fin 16), (7 : Fin 16)), ((13 : Fin 16), (8 : Fin 16)), ((13 : Fin 16), (9 : Fin 16)), ((13 : Fin 16), (10 : Fin 16)), ((13 : Fin 16), (12 : Fin 16)), ((14 : Fin 16), (0 : Fin 16)), ((14 : Fin 16), (1 : Fin 16)), ((14 : Fin 16), (2 : Fin 16)), ((14 : Fin 16), (3 : Fin 16)), ((14 : Fin 16), (5 : Fin 16)), ((14 : Fin 16), (7 : Fin 16)), ((14 : Fin 16), (9 : Fin 16)), ((14 : Fin 16), (11 : Fin 16)), ((15 : Fin 16), (0 : Fin 16)), ((15 : Fin 16), (1 : Fin 16)), ((15 : Fin 16), (2 : Fin 16)), ((15 : Fin 16), (3 : Fin 16)), ((15 : Fin 16), (4 : Fin 16)), ((15 : Fin 16), (7 : Fin 16)), ((15 : Fin 16), (9 : Fin 16))]

theorem base0_0244_unknowns : base0_0244.unknownList = base0_0244_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0244_leaf : List (Row 16 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 5), 2), (.pos (.paircap 11 14), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {2, 4} [0, 3, 5, 11]), 2), (.pos (.floor {3, 4} [0, 4, 5, 13]), 2),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 2), (.pos (.nosilent 0 7 1 2), 2),
    (.pos (.pair 1 5 (none : Option (Fin 16))), 1), (.pos (.nosilent 0 9 2 3), 2), (.pos (.sees 0 5 [6, 8, 10, 12, 14, 15]), 2),
    (.pos (.sees 5 0 [1, 7, 8]), 1), (.pos (.sees 5 1 [2, 7, 9, 10]), 1), (.pos (.sees 5 5 [6, 8, 10, 12, 14, 15]), 1),
    (.pos (.sees 14 4 [5, 11, 13, 15]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0244_leafM : List (List ℕ) :=
  [[], [], [], [], [2089], [8241], [], [], [], [], [], [54592], [386], [1668], [54592], [43040]]

/-- The masks are those of the entries. -/
theorem base0_0244_leafM_ok : base0_0244_leafM = base0_0244_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0244_plainE : base0_0244.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0244_inj : Function.Injective base0_0244.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0244_ok : Leaf.okPart base0_0244 [] base0_0244_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0244_chunk0 : Leaf.unkPartM base0_0244_leaf base0_0244_leafM (List.take 32 base0_0244_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0244_chunk1 : Leaf.unkPartM base0_0244_leaf base0_0244_leafM (List.take 32 (List.drop 32 base0_0244_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0244_chunk2 : Leaf.unkPartM base0_0244_leaf base0_0244_leafM (List.take 32 (List.drop 64 base0_0244_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0244_chunk3 : Leaf.unkPartM base0_0244_leaf base0_0244_leafM (List.take 32 (List.drop 96 base0_0244_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0244_chunk4 : Leaf.unkPartM base0_0244_leaf base0_0244_leafM (List.take 32 (List.drop 128 base0_0244_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 5. -/
theorem base0_0244_chunk5 : Leaf.unkPartM base0_0244_leaf base0_0244_leafM (List.take 32 (List.drop 160 base0_0244_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0244_rest : Leaf.restPart base0_0244 base0_0244_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0244_checked : Leaf.check base0_0244 [] base0_0244_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0244) (ok := base0_0244_leaf) (chunks := [(List.take 32 base0_0244_U), (List.take 32 (List.drop 32 base0_0244_U)), (List.take 32 (List.drop 64 base0_0244_U)), (List.take 32 (List.drop 96 base0_0244_U)), (List.take 32 (List.drop 128 base0_0244_U)), (List.take 32 (List.drop 160 base0_0244_U))]) base0_0244_ok rfl ?_ base0_0244_leafM_ok ?_ base0_0244_rest
  · rw [base0_0244_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0244_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0244_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0244_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0244_chunk3
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0244_chunk4
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0244_chunk5

/-- The labels, the sizes of their classes and the ordered edge total of
representative 245. A private group that is empty is not listed. -/
def base0_0245 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 5}, {1, 2}, {1, 5}, {2, 5}, {3, 4}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 2, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0245_nz : NeZero base0_0245.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0245_U : List (Fin base0_0245.n × Fin base0_0245.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base0_0245_unknowns : base0_0245.unknownList = base0_0245_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0245_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 7), (.pos (.cap 1), 2), (.pos (.cap 2), 2),
    (.pos (.cap 3), 2), (.pos (.cap 5), 2), (.pos (.cap 6), 2),
    (.pos (.paircap 4 5), 4), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 7), (.pos (.impossibleFloor {3, 4} [0, 4, 5, 12]), 7),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 9]), 2), (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7, 8, 10]), 2), (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 12]), 2),
    (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 9, 10, 11]), 2), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 12]), 2), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 12]), 2),
    (.pos (.floor {0, 2, 4, 5} [0, 1, 3, 5, 6, 8, 11, 13]), 2), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1), (.pos (.contact 0 4), 1), (.pos (.nosilent 0 7 1 2), 3),
    (.pos (.nosilent 0 9 2 3), 3), (.pos (.sees 0 4 [5, 12, 13]), 1), (.pos (.sees 0 5 [6, 8, 10, 11, 13]), 3),
    (.pos (.sees 5 1 [2, 7, 9, 10]), 2), (.pos (.sees 6 3 [4, 12]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0245_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [655], [1479], [4147], [3661], [4149], [4153], [10603], [], [], [], [], [], [], [12320], [11584], [1668], [4112]]

/-- The masks are those of the entries. -/
theorem base0_0245_leafM_ok : base0_0245_leafM = base0_0245_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0245_plainE : base0_0245.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0245_inj : Function.Injective base0_0245.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0245_ok : Leaf.okPart base0_0245 [] base0_0245_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0245_chunk0 : Leaf.unkPartM base0_0245_leaf base0_0245_leafM (List.take 32 base0_0245_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0245_chunk1 : Leaf.unkPartM base0_0245_leaf base0_0245_leafM (List.take 32 (List.drop 32 base0_0245_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0245_chunk2 : Leaf.unkPartM base0_0245_leaf base0_0245_leafM (List.take 32 (List.drop 64 base0_0245_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0245_chunk3 : Leaf.unkPartM base0_0245_leaf base0_0245_leafM (List.take 32 (List.drop 96 base0_0245_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0245_chunk4 : Leaf.unkPartM base0_0245_leaf base0_0245_leafM (List.take 32 (List.drop 128 base0_0245_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0245_rest : Leaf.restPart base0_0245 base0_0245_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0245_checked : Leaf.check base0_0245 [] base0_0245_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0245) (ok := base0_0245_leaf) (chunks := [(List.take 32 base0_0245_U), (List.take 32 (List.drop 32 base0_0245_U)), (List.take 32 (List.drop 64 base0_0245_U)), (List.take 32 (List.drop 96 base0_0245_U)), (List.take 32 (List.drop 128 base0_0245_U))]) base0_0245_ok rfl ?_ base0_0245_leafM_ok ?_ base0_0245_rest
  · rw [base0_0245_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0245_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0245_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0245_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0245_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0245_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 246. A private group that is empty is not listed. -/
def base0_0246 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 5}, {1, 4}, {2, 3}, {2, 5}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 2, 2, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0246_nz : NeZero base0_0246.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0246_U : List (Fin base0_0246.n × Fin base0_0246.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (10 : Fin 14))]

theorem base0_0246_unknowns : base0_0246.unknownList = base0_0246_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0246_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 2 5), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.floor {1, 4} [0, 2, 5, 9]), 1), (.pos (.impossibleFloor {2, 3} [0, 3, 4, 10]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.nosilent 0 10 3 4), 1), (.pos (.sees 0 5 [6, 8, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0246_leafM : List (List ℕ) :=
  [[], [], [17], [], [549], [], [], [], [], [], [14656]]

/-- The masks are those of the entries. -/
theorem base0_0246_leafM_ok : base0_0246_leafM = base0_0246_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0246_plainE : base0_0246.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0246_inj : Function.Injective base0_0246.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0246_ok : Leaf.okPart base0_0246 [] base0_0246_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0246_chunk0 : Leaf.unkPartM base0_0246_leaf base0_0246_leafM (List.take 32 base0_0246_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0246_chunk1 : Leaf.unkPartM base0_0246_leaf base0_0246_leafM (List.take 32 (List.drop 32 base0_0246_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0246_chunk2 : Leaf.unkPartM base0_0246_leaf base0_0246_leafM (List.take 32 (List.drop 64 base0_0246_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0246_chunk3 : Leaf.unkPartM base0_0246_leaf base0_0246_leafM (List.take 32 (List.drop 96 base0_0246_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0246_chunk4 : Leaf.unkPartM base0_0246_leaf base0_0246_leafM (List.take 32 (List.drop 128 base0_0246_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0246_rest : Leaf.restPart base0_0246 base0_0246_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0246_checked : Leaf.check base0_0246 [] base0_0246_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0246) (ok := base0_0246_leaf) (chunks := [(List.take 32 base0_0246_U), (List.take 32 (List.drop 32 base0_0246_U)), (List.take 32 (List.drop 64 base0_0246_U)), (List.take 32 (List.drop 96 base0_0246_U)), (List.take 32 (List.drop 128 base0_0246_U))]) base0_0246_ok rfl ?_ base0_0246_leafM_ok ?_ base0_0246_rest
  · rw [base0_0246_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0246_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0246_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0246_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0246_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0246_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 247. A private group that is empty is not listed. -/
def base0_0247 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 5}, {1, 4}, {2, 3}, {2, 4}, {2, 5}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0247_nz : NeZero base0_0247.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0247_U : List (Fin base0_0247.n × Fin base0_0247.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (14 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (13 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (11 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (10 : Fin 15))]

theorem base0_0247_unknowns : base0_0247.unknownList = base0_0247_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0247_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 5), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1),
    (.pos (.floor {1, 4} [0, 2, 5, 9]), 1), (.pos (.floor {2, 4} [0, 3, 5, 11]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 4), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 10 3 4), 1),
    (.pos (.sees 0 5 [6, 8, 12, 13, 14]), 1), (.pos (.sees 5 0 [1, 7, 8]), 1), (.pos (.sees 5 3 [4, 10, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0247_leafM : List (List ℕ) :=
  [[], [], [], [549], [2089], [], [], [], [], [28992], [386], [9232]]

/-- The masks are those of the entries. -/
theorem base0_0247_leafM_ok : base0_0247_leafM = base0_0247_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0247_plainE : base0_0247.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0247_inj : Function.Injective base0_0247.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0247_ok : Leaf.okPart base0_0247 [] base0_0247_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0247_chunk0 : Leaf.unkPartM base0_0247_leaf base0_0247_leafM (List.take 32 base0_0247_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0247_chunk1 : Leaf.unkPartM base0_0247_leaf base0_0247_leafM (List.take 32 (List.drop 32 base0_0247_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0247_chunk2 : Leaf.unkPartM base0_0247_leaf base0_0247_leafM (List.take 32 (List.drop 64 base0_0247_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0247_chunk3 : Leaf.unkPartM base0_0247_leaf base0_0247_leafM (List.take 32 (List.drop 96 base0_0247_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0247_chunk4 : Leaf.unkPartM base0_0247_leaf base0_0247_leafM (List.take 32 (List.drop 128 base0_0247_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0247_rest : Leaf.restPart base0_0247 base0_0247_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0247_checked : Leaf.check base0_0247 [] base0_0247_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0247) (ok := base0_0247_leaf) (chunks := [(List.take 32 base0_0247_U), (List.take 32 (List.drop 32 base0_0247_U)), (List.take 32 (List.drop 64 base0_0247_U)), (List.take 32 (List.drop 96 base0_0247_U)), (List.take 32 (List.drop 128 base0_0247_U))]) base0_0247_ok rfl ?_ base0_0247_leafM_ok ?_ base0_0247_rest
  · rw [base0_0247_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0247_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0247_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0247_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0247_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0247_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 248. A private group that is empty is not listed. -/
def base0_0248 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 5}, {1, 4}, {2, 4}, {2, 5}, {3, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 2, 2, 1, 3], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0248_nz : NeZero base0_0248.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0248_U : List (Fin base0_0248.n × Fin base0_0248.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (12 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (10 : Fin 13))]

theorem base0_0248_unknowns : base0_0248.unknownList = base0_0248_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0248_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 5), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1),
    (.pos (.floor {1, 4} [0, 2, 5, 9]), 1), (.pos (.floor {2, 4} [0, 3, 5, 10]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 4), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.sees 0 5 [6, 8, 11, 12]), 1),
    (.pos (.sees 5 0 [1, 7, 8]), 1), (.pos (.sees 5 3 [4, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0248_leafM : List (List ℕ) :=
  [[], [], [], [549], [1065], [], [], [], [6464], [386], [4112]]

/-- The masks are those of the entries. -/
theorem base0_0248_leafM_ok : base0_0248_leafM = base0_0248_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0248_plainE : base0_0248.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0248_inj : Function.Injective base0_0248.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0248_ok : Leaf.okPart base0_0248 [] base0_0248_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0248_chunk0 : Leaf.unkPartM base0_0248_leaf base0_0248_leafM (List.take 32 base0_0248_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0248_chunk1 : Leaf.unkPartM base0_0248_leaf base0_0248_leafM (List.take 32 (List.drop 32 base0_0248_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0248_chunk2 : Leaf.unkPartM base0_0248_leaf base0_0248_leafM (List.take 32 (List.drop 64 base0_0248_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0248_chunk3 : Leaf.unkPartM base0_0248_leaf base0_0248_leafM (List.take 32 (List.drop 96 base0_0248_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0248_rest : Leaf.restPart base0_0248 base0_0248_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0248_checked : Leaf.check base0_0248 [] base0_0248_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0248) (ok := base0_0248_leaf) (chunks := [(List.take 32 base0_0248_U), (List.take 32 (List.drop 32 base0_0248_U)), (List.take 32 (List.drop 64 base0_0248_U)), (List.take 32 (List.drop 96 base0_0248_U))]) base0_0248_ok rfl ?_ base0_0248_leafM_ok ?_ base0_0248_rest
  · rw [base0_0248_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0248_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0248_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0248_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0248_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 249. A private group that is empty is not listed. -/
def base0_0249 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 5}, {1, 4}, {2, 4}, {2, 5}, {3, 4}, {3, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 2, 1, 2, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0249_nz : NeZero base0_0249.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0249_U : List (Fin base0_0249.n × Fin base0_0249.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (10 : Fin 14))]

theorem base0_0249_unknowns : base0_0249.unknownList = base0_0249_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0249_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {1} [0, 2]), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.sees 0 4 [5, 9, 10, 12]), 1), (.pos (.sees 0 5 [6, 8, 11, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0249_leafM : List (List ℕ) :=
  [[], [5], [17], [], [], [], [], [5664], [10560]]

/-- The masks are those of the entries. -/
theorem base0_0249_leafM_ok : base0_0249_leafM = base0_0249_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0249_plainE : base0_0249.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0249_inj : Function.Injective base0_0249.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0249_ok : Leaf.okPart base0_0249 [] base0_0249_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0249_chunk0 : Leaf.unkPartM base0_0249_leaf base0_0249_leafM (List.take 32 base0_0249_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0249_chunk1 : Leaf.unkPartM base0_0249_leaf base0_0249_leafM (List.take 32 (List.drop 32 base0_0249_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0249_chunk2 : Leaf.unkPartM base0_0249_leaf base0_0249_leafM (List.take 32 (List.drop 64 base0_0249_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0249_chunk3 : Leaf.unkPartM base0_0249_leaf base0_0249_leafM (List.take 32 (List.drop 96 base0_0249_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0249_chunk4 : Leaf.unkPartM base0_0249_leaf base0_0249_leafM (List.take 32 (List.drop 128 base0_0249_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0249_rest : Leaf.restPart base0_0249 base0_0249_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0249_checked : Leaf.check base0_0249 [] base0_0249_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0249) (ok := base0_0249_leaf) (chunks := [(List.take 32 base0_0249_U), (List.take 32 (List.drop 32 base0_0249_U)), (List.take 32 (List.drop 64 base0_0249_U)), (List.take 32 (List.drop 96 base0_0249_U)), (List.take 32 (List.drop 128 base0_0249_U))]) base0_0249_ok rfl ?_ base0_0249_leafM_ok ?_ base0_0249_rest
  · rw [base0_0249_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0249_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0249_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0249_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0249_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0249_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 250. A private group that is empty is not listed. -/
def base0_0250 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 5}, {1, 4}, {1, 5}, {2, 3}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 3, 3], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0250_nz : NeZero base0_0250.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0250_U : List (Fin base0_0250.n × Fin base0_0250.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (6 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((11 : Fin 13), (12 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (11 : Fin 13))]

theorem base0_0250_unknowns : base0_0250.unknownList = base0_0250_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0250_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 1), (.pos (.cap 6), 1),
    (.pos (.cap 10), 1), (.pos (.paircap 3 4), 2), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2),
    (.pos (.impossibleFloor {2, 3} [0, 3, 4, 11]), 2), (.pos (.innerFloor {2, 3} [0, 3, 4, 11]), 1), (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7, 8, 10]), 1),
    (.pos (.impossibleFloor {0, 2, 3} [0, 1, 3, 4, 11]), 2), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 11]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 9, 10, 12]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.sees 0 5 [6, 8, 10, 12]), 1), (.pos (.sees 6 2 [3, 11]), 1), (.pos (.sees 10 2 [3, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0250_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [2073], [1479], [], [2077], [5733], [], [], [], [5440], [2056], [2056]]

/-- The masks are those of the entries. -/
theorem base0_0250_leafM_ok : base0_0250_leafM = base0_0250_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0250_plainE : base0_0250.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0250_inj : Function.Injective base0_0250.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0250_ok : Leaf.okPart base0_0250 [] base0_0250_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0250_chunk0 : Leaf.unkPartM base0_0250_leaf base0_0250_leafM (List.take 32 base0_0250_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0250_chunk1 : Leaf.unkPartM base0_0250_leaf base0_0250_leafM (List.take 32 (List.drop 32 base0_0250_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0250_chunk2 : Leaf.unkPartM base0_0250_leaf base0_0250_leafM (List.take 32 (List.drop 64 base0_0250_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0250_chunk3 : Leaf.unkPartM base0_0250_leaf base0_0250_leafM (List.take 32 (List.drop 96 base0_0250_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0250_rest : Leaf.restPart base0_0250 base0_0250_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0250_checked : Leaf.check base0_0250 [] base0_0250_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0250) (ok := base0_0250_leaf) (chunks := [(List.take 32 base0_0250_U), (List.take 32 (List.drop 32 base0_0250_U)), (List.take 32 (List.drop 64 base0_0250_U)), (List.take 32 (List.drop 96 base0_0250_U))]) base0_0250_ok rfl ?_ base0_0250_leafM_ok ?_ base0_0250_rest
  · rw [base0_0250_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0250_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0250_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0250_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0250_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 251. A private group that is empty is not listed. -/
def base0_0251 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 5}, {1, 4}, {1, 5}, {2, 3}, {2, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 2, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0251_nz : NeZero base0_0251.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0251_U : List (Fin base0_0251.n × Fin base0_0251.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((11 : Fin 15), (14 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (6 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (13 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (12 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (11 : Fin 15))]

theorem base0_0251_unknowns : base0_0251.unknownList = base0_0251_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0251_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 9), (.pos (.cap 1), 2), (.pos (.cap 2), 2),
    (.pos (.cap 3), 4), (.pos (.cap 4), 2), (.pos (.cap 5), 2),
    (.pos (.cap 6), 2), (.pos (.paircap 9 13), 2), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 9),
    (.pos (.impossibleFloor {2, 3} [0, 3, 4, 11]), 9), (.pos (.floor {2, 4} [0, 3, 5, 12]), 2), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 2),
    (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7, 8, 10]), 2), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 11]), 2), (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 8, 13]), 2),
    (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 11]), 2), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9, 12]), 2), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 11, 12]), 2),
    (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 9, 10, 13, 14]), 2), (.pos (.contact 0 1), 3), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 4), 1), (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 5),
    (.pos (.pair 1 3 (none : Option (Fin 15))), 2), (.pos (.nosilent 0 11 3 4), 2), (.pos (.sees 0 2 [3, 11, 12]), 1),
    (.pos (.sees 0 4 [5, 9, 12, 14]), 2), (.pos (.sees 0 5 [6, 8, 10, 13, 14]), 5), (.pos (.sees 1 4 [5, 9, 12, 14]), 2),
    (.pos (.sees 3 5 [6, 8, 10, 13, 14]), 4), (.pos (.sees 5 0 [1, 7, 8]), 2), (.pos (.sees 6 2 [3, 11, 12]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0251_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [4137], [143], [1479], [2075], [8531], [2077], [4653], [6201], [26229], [], [], [], [], [], [], [], [6152], [21024], [25920], [21024], [25920], [386], [6152]]

/-- The masks are those of the entries. -/
theorem base0_0251_leafM_ok : base0_0251_leafM = base0_0251_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0251_plainE : base0_0251.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0251_inj : Function.Injective base0_0251.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0251_ok : Leaf.okPart base0_0251 [] base0_0251_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0251_chunk0 : Leaf.unkPartM base0_0251_leaf base0_0251_leafM (List.take 32 base0_0251_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0251_chunk1 : Leaf.unkPartM base0_0251_leaf base0_0251_leafM (List.take 32 (List.drop 32 base0_0251_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0251_chunk2 : Leaf.unkPartM base0_0251_leaf base0_0251_leafM (List.take 32 (List.drop 64 base0_0251_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0251_chunk3 : Leaf.unkPartM base0_0251_leaf base0_0251_leafM (List.take 32 (List.drop 96 base0_0251_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0251_chunk4 : Leaf.unkPartM base0_0251_leaf base0_0251_leafM (List.take 32 (List.drop 128 base0_0251_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0251_rest : Leaf.restPart base0_0251 base0_0251_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0251_checked : Leaf.check base0_0251 [] base0_0251_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0251) (ok := base0_0251_leaf) (chunks := [(List.take 32 base0_0251_U), (List.take 32 (List.drop 32 base0_0251_U)), (List.take 32 (List.drop 64 base0_0251_U)), (List.take 32 (List.drop 96 base0_0251_U)), (List.take 32 (List.drop 128 base0_0251_U))]) base0_0251_ok rfl ?_ base0_0251_leafM_ok ?_ base0_0251_rest
  · rw [base0_0251_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0251_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0251_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0251_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0251_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0251_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 252. A private group that is empty is not listed. -/
def base0_0252 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 5}, {1, 4}, {1, 5}, {2, 3}, {2, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 2, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0252_nz : NeZero base0_0252.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0252_U : List (Fin base0_0252.n × Fin base0_0252.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((11 : Fin 15), (14 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (6 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (13 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (12 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (11 : Fin 15))]

theorem base0_0252_unknowns : base0_0252.unknownList = base0_0252_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0252_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 5), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1),
    (.pos (.floor {1, 4} [0, 2, 5, 9]), 1), (.pos (.floor {2, 4} [0, 3, 5, 12]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 4), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 11 3 4), 1),
    (.pos (.sees 0 5 [6, 8, 10, 13, 14]), 1), (.pos (.sees 5 0 [1, 7, 8]), 1), (.pos (.sees 5 3 [4, 11, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0252_leafM : List (List ℕ) :=
  [[], [], [], [549], [4137], [], [], [], [], [25920], [386], [10256]]

/-- The masks are those of the entries. -/
theorem base0_0252_leafM_ok : base0_0252_leafM = base0_0252_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0252_plainE : base0_0252.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0252_inj : Function.Injective base0_0252.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0252_ok : Leaf.okPart base0_0252 [] base0_0252_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0252_chunk0 : Leaf.unkPartM base0_0252_leaf base0_0252_leafM (List.take 32 base0_0252_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0252_chunk1 : Leaf.unkPartM base0_0252_leaf base0_0252_leafM (List.take 32 (List.drop 32 base0_0252_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0252_chunk2 : Leaf.unkPartM base0_0252_leaf base0_0252_leafM (List.take 32 (List.drop 64 base0_0252_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0252_chunk3 : Leaf.unkPartM base0_0252_leaf base0_0252_leafM (List.take 32 (List.drop 96 base0_0252_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0252_chunk4 : Leaf.unkPartM base0_0252_leaf base0_0252_leafM (List.take 32 (List.drop 128 base0_0252_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0252_rest : Leaf.restPart base0_0252 base0_0252_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0252_checked : Leaf.check base0_0252 [] base0_0252_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0252) (ok := base0_0252_leaf) (chunks := [(List.take 32 base0_0252_U), (List.take 32 (List.drop 32 base0_0252_U)), (List.take 32 (List.drop 64 base0_0252_U)), (List.take 32 (List.drop 96 base0_0252_U)), (List.take 32 (List.drop 128 base0_0252_U))]) base0_0252_ok rfl ?_ base0_0252_leafM_ok ?_ base0_0252_rest
  · rw [base0_0252_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0252_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0252_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0252_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0252_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0252_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 253. A private group that is empty is not listed. -/
def base0_0253 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 5}, {1, 4}, {1, 5}, {2, 3}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0253_nz : NeZero base0_0253.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0253_U : List (Fin base0_0253.n × Fin base0_0253.n) :=
  [((0 : Fin 17), (0 : Fin 17)), ((0 : Fin 17), (1 : Fin 17)), ((0 : Fin 17), (2 : Fin 17)), ((0 : Fin 17), (3 : Fin 17)), ((0 : Fin 17), (4 : Fin 17)), ((0 : Fin 17), (5 : Fin 17)), ((0 : Fin 17), (6 : Fin 17)), ((0 : Fin 17), (7 : Fin 17)), ((0 : Fin 17), (8 : Fin 17)), ((0 : Fin 17), (9 : Fin 17)), ((0 : Fin 17), (10 : Fin 17)), ((0 : Fin 17), (11 : Fin 17)), ((0 : Fin 17), (12 : Fin 17)), ((0 : Fin 17), (13 : Fin 17)), ((0 : Fin 17), (14 : Fin 17)), ((0 : Fin 17), (15 : Fin 17)), ((0 : Fin 17), (16 : Fin 17)), ((1 : Fin 17), (0 : Fin 17)), ((1 : Fin 17), (2 : Fin 17)), ((1 : Fin 17), (3 : Fin 17)), ((1 : Fin 17), (4 : Fin 17)), ((1 : Fin 17), (5 : Fin 17)), ((1 : Fin 17), (6 : Fin 17)), ((1 : Fin 17), (9 : Fin 17)), ((1 : Fin 17), (10 : Fin 17)), ((1 : Fin 17), (11 : Fin 17)), ((1 : Fin 17), (12 : Fin 17)), ((1 : Fin 17), (13 : Fin 17)), ((1 : Fin 17), (14 : Fin 17)), ((1 : Fin 17), (15 : Fin 17)), ((1 : Fin 17), (16 : Fin 17)), ((2 : Fin 17), (0 : Fin 17)), ((2 : Fin 17), (1 : Fin 17)), ((2 : Fin 17), (3 : Fin 17)), ((2 : Fin 17), (4 : Fin 17)), ((2 : Fin 17), (5 : Fin 17)), ((2 : Fin 17), (6 : Fin 17)), ((2 : Fin 17), (8 : Fin 17)), ((2 : Fin 17), (11 : Fin 17)), ((2 : Fin 17), (12 : Fin 17)), ((2 : Fin 17), (13 : Fin 17)), ((2 : Fin 17), (14 : Fin 17)), ((2 : Fin 17), (15 : Fin 17)), ((2 : Fin 17), (16 : Fin 17)), ((3 : Fin 17), (0 : Fin 17)), ((3 : Fin 17), (1 : Fin 17)), ((3 : Fin 17), (2 : Fin 17)), ((3 : Fin 17), (4 : Fin 17)), ((3 : Fin 17), (5 : Fin 17)), ((3 : Fin 17), (6 : Fin 17)), ((3 : Fin 17), (7 : Fin 17)), ((3 : Fin 17), (8 : Fin 17)), ((3 : Fin 17), (9 : Fin 17)), ((3 : Fin 17), (10 : Fin 17)), ((3 : Fin 17), (14 : Fin 17)), ((3 : Fin 17), (15 : Fin 17)), ((3 : Fin 17), (16 : Fin 17)), ((4 : Fin 17), (0 : Fin 17)), ((4 : Fin 17), (1 : Fin 17)), ((4 : Fin 17), (2 : Fin 17)), ((4 : Fin 17), (3 : Fin 17)), ((4 : Fin 17), (5 : Fin 17)), ((4 : Fin 17), (6 : Fin 17)), ((4 : Fin 17), (7 : Fin 17)), ((4 : Fin 17), (8 : Fin 17)), ((4 : Fin 17), (9 : Fin 17)), ((4 : Fin 17), (10 : Fin 17)), ((4 : Fin 17), (12 : Fin 17)), ((4 : Fin 17), (13 : Fin 17)), ((4 : Fin 17), (16 : Fin 17)), ((5 : Fin 17), (0 : Fin 17)), ((5 : Fin 17), (1 : Fin 17)), ((5 : Fin 17), (2 : Fin 17)), ((5 : Fin 17), (3 : Fin 17)), ((5 : Fin 17), (4 : Fin 17)), ((5 : Fin 17), (6 : Fin 17)), ((5 : Fin 17), (7 : Fin 17)), ((5 : Fin 17), (8 : Fin 17)), ((5 : Fin 17), (10 : Fin 17)), ((5 : Fin 17), (11 : Fin 17)), ((5 : Fin 17), (13 : Fin 17)), ((5 : Fin 17), (15 : Fin 17)), ((6 : Fin 17), (0 : Fin 17)), ((6 : Fin 17), (1 : Fin 17)), ((6 : Fin 17), (2 : Fin 17)), ((6 : Fin 17), (3 : Fin 17)), ((6 : Fin 17), (4 : Fin 17)), ((6 : Fin 17), (5 : Fin 17)), ((6 : Fin 17), (7 : Fin 17)), ((6 : Fin 17), (9 : Fin 17)), ((6 : Fin 17), (11 : Fin 17)), ((6 : Fin 17), (12 : Fin 17)), ((6 : Fin 17), (14 : Fin 17)), ((7 : Fin 17), (0 : Fin 17)), ((7 : Fin 17), (3 : Fin 17)), ((7 : Fin 17), (4 : Fin 17)), ((7 : Fin 17), (5 : Fin 17)), ((7 : Fin 17), (6 : Fin 17)), ((7 : Fin 17), (11 : Fin 17)), ((7 : Fin 17), (12 : Fin 17)), ((7 : Fin 17), (13 : Fin 17)), ((7 : Fin 17), (14 : Fin 17)), ((7 : Fin 17), (15 : Fin 17)), ((7 : Fin 17), (16 : Fin 17)), ((8 : Fin 17), (0 : Fin 17)), ((8 : Fin 17), (2 : Fin 17)), ((8 : Fin 17), (3 : Fin 17)), ((8 : Fin 17), (4 : Fin 17)), ((8 : Fin 17), (5 : Fin 17)), ((8 : Fin 17), (9 : Fin 17)), ((8 : Fin 17), (11 : Fin 17)), ((8 : Fin 17), (12 : Fin 17)), ((8 : Fin 17), (14 : Fin 17)), ((9 : Fin 17), (0 : Fin 17)), ((9 : Fin 17), (1 : Fin 17)), ((9 : Fin 17), (3 : Fin 17)), ((9 : Fin 17), (4 : Fin 17)), ((9 : Fin 17), (6 : Fin 17)), ((9 : Fin 17), (8 : Fin 17)), ((9 : Fin 17), (11 : Fin 17)), ((9 : Fin 17), (13 : Fin 17)), ((9 : Fin 17), (15 : Fin 17)), ((10 : Fin 17), (0 : Fin 17)), ((10 : Fin 17), (1 : Fin 17)), ((10 : Fin 17), (3 : Fin 17)), ((10 : Fin 17), (4 : Fin 17)), ((10 : Fin 17), (5 : Fin 17)), ((10 : Fin 17), (11 : Fin 17)), ((10 : Fin 17), (12 : Fin 17)), ((10 : Fin 17), (14 : Fin 17)), ((11 : Fin 17), (0 : Fin 17)), ((11 : Fin 17), (1 : Fin 17)), ((11 : Fin 17), (2 : Fin 17)), ((11 : Fin 17), (5 : Fin 17)), ((11 : Fin 17), (6 : Fin 17)), ((11 : Fin 17), (7 : Fin 17)), ((11 : Fin 17), (8 : Fin 17)), ((11 : Fin 17), (9 : Fin 17)), ((11 : Fin 17), (10 : Fin 17)), ((11 : Fin 17), (16 : Fin 17)), ((12 : Fin 17), (0 : Fin 17)), ((12 : Fin 17), (1 : Fin 17)), ((12 : Fin 17), (2 : Fin 17)), ((12 : Fin 17), (4 : Fin 17)), ((12 : Fin 17), (6 : Fin 17)), ((12 : Fin 17), (7 : Fin 17)), ((12 : Fin 17), (8 : Fin 17)), ((12 : Fin 17), (10 : Fin 17)), ((12 : Fin 17), (15 : Fin 17)), ((13 : Fin 17), (0 : Fin 17)), ((13 : Fin 17), (1 : Fin 17)), ((13 : Fin 17), (2 : Fin 17)), ((13 : Fin 17), (4 : Fin 17)), ((13 : Fin 17), (5 : Fin 17)), ((13 : Fin 17), (7 : Fin 17)), ((13 : Fin 17), (9 : Fin 17)), ((13 : Fin 17), (14 : Fin 17)), ((14 : Fin 17), (0 : Fin 17)), ((14 : Fin 17), (1 : Fin 17)), ((14 : Fin 17), (2 : Fin 17)), ((14 : Fin 17), (3 : Fin 17)), ((14 : Fin 17), (6 : Fin 17)), ((14 : Fin 17), (7 : Fin 17)), ((14 : Fin 17), (8 : Fin 17)), ((14 : Fin 17), (10 : Fin 17)), ((14 : Fin 17), (13 : Fin 17)), ((15 : Fin 17), (0 : Fin 17)), ((15 : Fin 17), (1 : Fin 17)), ((15 : Fin 17), (2 : Fin 17)), ((15 : Fin 17), (3 : Fin 17)), ((15 : Fin 17), (5 : Fin 17)), ((15 : Fin 17), (7 : Fin 17)), ((15 : Fin 17), (9 : Fin 17)), ((15 : Fin 17), (12 : Fin 17)), ((16 : Fin 17), (0 : Fin 17)), ((16 : Fin 17), (1 : Fin 17)), ((16 : Fin 17), (2 : Fin 17)), ((16 : Fin 17), (3 : Fin 17)), ((16 : Fin 17), (4 : Fin 17)), ((16 : Fin 17), (7 : Fin 17)), ((16 : Fin 17), (11 : Fin 17))]

theorem base0_0253_unknowns : base0_0253.unknownList = base0_0253_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0253_leaf : List (Row 17 × ℤ) :=
  [
    (.pos (.cap 0), 6), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.cap 4), 1), (.pos (.cap 5), 3), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 6),
    (.pos (.floor {1, 2} [0, 2, 3]), 1), (.pos (.floor {1, 4} [0, 2, 5, 9]), 2), (.pos (.floor {2, 3} [0, 3, 4, 11]), 1),
    (.pos (.floor {2, 4} [0, 3, 5, 12]), 2), (.pos (.floor {3, 4} [0, 4, 5, 14]), 2), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 1),
    (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9, 12]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 14]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 11, 12, 14]), 1),
    (.pos (.contact 0 1), 5), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.contact 0 4), 1), (.pos (.nosilent 0 7 1 2), 5), (.pos (.pair 1 3 (none : Option (Fin 17))), 1),
    (.pos (.pair 1 5 (none : Option (Fin 17))), 3), (.pos (.nosilent 0 11 3 4), 4), (.pos (.sees 0 5 [6, 8, 10, 13, 15, 16]), 6),
    (.pos (.sees 2 5 [6, 8, 10, 13, 15, 16]), 1), (.pos (.sees 3 5 [6, 8, 10, 13, 15, 16]), 1), (.pos (.sees 4 5 [6, 8, 10, 13, 15, 16]), 1),
    (.pos (.sees 5 5 [6, 8, 10, 13, 15, 16]), 3)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0253_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [13], [549], [2073], [4137], [16433], [151], [4653], [16949], [22585], [], [], [], [], [], [], [], [], [107840], [107840], [107840], [107840], [107840]]

/-- The masks are those of the entries. -/
theorem base0_0253_leafM_ok : base0_0253_leafM = base0_0253_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0253_plainE : base0_0253.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0253_inj : Function.Injective base0_0253.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0253_ok : Leaf.okPart base0_0253 [] base0_0253_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0253_chunk0 : Leaf.unkPartM base0_0253_leaf base0_0253_leafM (List.take 32 base0_0253_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0253_chunk1 : Leaf.unkPartM base0_0253_leaf base0_0253_leafM (List.take 32 (List.drop 32 base0_0253_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0253_chunk2 : Leaf.unkPartM base0_0253_leaf base0_0253_leafM (List.take 32 (List.drop 64 base0_0253_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0253_chunk3 : Leaf.unkPartM base0_0253_leaf base0_0253_leafM (List.take 32 (List.drop 96 base0_0253_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0253_chunk4 : Leaf.unkPartM base0_0253_leaf base0_0253_leafM (List.take 32 (List.drop 128 base0_0253_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 5. -/
theorem base0_0253_chunk5 : Leaf.unkPartM base0_0253_leaf base0_0253_leafM (List.take 32 (List.drop 160 base0_0253_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0253_rest : Leaf.restPart base0_0253 base0_0253_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0253_checked : Leaf.check base0_0253 [] base0_0253_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0253) (ok := base0_0253_leaf) (chunks := [(List.take 32 base0_0253_U), (List.take 32 (List.drop 32 base0_0253_U)), (List.take 32 (List.drop 64 base0_0253_U)), (List.take 32 (List.drop 96 base0_0253_U)), (List.take 32 (List.drop 128 base0_0253_U)), (List.take 32 (List.drop 160 base0_0253_U))]) base0_0253_ok rfl ?_ base0_0253_leafM_ok ?_ base0_0253_rest
  · rw [base0_0253_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0253_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0253_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0253_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0253_chunk3
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0253_chunk4
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0253_chunk5

/-- The labels, the sizes of their classes and the ordered edge total of
representative 254. A private group that is empty is not listed. -/
def base0_0254 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 5}, {1, 4}, {1, 5}, {2, 4}, {3, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 3, 3], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0254_nz : NeZero base0_0254.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0254_U : List (Fin base0_0254.n × Fin base0_0254.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (6 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((11 : Fin 13), (12 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (11 : Fin 13))]

theorem base0_0254_unknowns : base0_0254.unknownList = base0_0254_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0254_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 4), 1), (.pos (.cap 5), 2), (.pos (.cap 6), 1),
    (.pos (.paircap 3 5), 1), (.pos (.paircap 3 9), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 4),
    (.pos (.impossibleFloor {2, 4} [0, 3, 5, 11]), 4), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 9]), 1), (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7, 8, 10]), 1),
    (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 11]), 1), (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 8, 12]), 1), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9, 11]), 1),
    (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 10, 12]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 11]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 3), 1), (.pos (.contact 0 4), 1),
    (.pos (.nosilent 0 7 1 2), 2), (.pos (.pair 1 4 (none : Option (Fin 13))), 1), (.pos (.sees 0 4 [5, 9, 11]), 1),
    (.pos (.sees 0 5 [6, 8, 10, 12]), 2), (.pos (.sees 5 0 [1, 7, 8]), 1), (.pos (.sees 5 3 [4, 12]), 1),
    (.pos (.sees 5 5 [6, 8, 10, 12]), 1), (.pos (.sees 6 4 [5, 9, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0254_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [679], [1479], [2091], [4435], [2605], [565], [5205], [2105], [], [], [], [], [], [2592], [5440], [386], [4112], [5440], [2592]]

/-- The masks are those of the entries. -/
theorem base0_0254_leafM_ok : base0_0254_leafM = base0_0254_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0254_plainE : base0_0254.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0254_inj : Function.Injective base0_0254.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0254_ok : Leaf.okPart base0_0254 [] base0_0254_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0254_chunk0 : Leaf.unkPartM base0_0254_leaf base0_0254_leafM (List.take 32 base0_0254_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0254_chunk1 : Leaf.unkPartM base0_0254_leaf base0_0254_leafM (List.take 32 (List.drop 32 base0_0254_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0254_chunk2 : Leaf.unkPartM base0_0254_leaf base0_0254_leafM (List.take 32 (List.drop 64 base0_0254_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0254_chunk3 : Leaf.unkPartM base0_0254_leaf base0_0254_leafM (List.take 32 (List.drop 96 base0_0254_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0254_rest : Leaf.restPart base0_0254 base0_0254_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0254_checked : Leaf.check base0_0254 [] base0_0254_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0254) (ok := base0_0254_leaf) (chunks := [(List.take 32 base0_0254_U), (List.take 32 (List.drop 32 base0_0254_U)), (List.take 32 (List.drop 64 base0_0254_U)), (List.take 32 (List.drop 96 base0_0254_U))]) base0_0254_ok rfl ?_ base0_0254_leafM_ok ?_ base0_0254_rest
  · rw [base0_0254_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0254_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0254_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0254_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0254_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 255. A private group that is empty is not listed. -/
def base0_0255 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 5}, {1, 4}, {1, 5}, {2, 4}, {2, 5}, {3, 4}, {3, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 2, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0255_nz : NeZero base0_0255.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0255_U : List (Fin base0_0255.n × Fin base0_0255.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (14 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((11 : Fin 15), (14 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (13 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (6 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (12 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (5 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (11 : Fin 15))]

theorem base0_0255_unknowns : base0_0255.unknownList = base0_0255_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0255_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {1} [0, 2]), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 4), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.sees 0 4 [5, 9, 11, 13]), 1), (.pos (.sees 0 5 [6, 8, 10, 12, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0255_leafM : List (List ℕ) :=
  [[], [5], [9], [], [], [], [], [10784], [21824]]

/-- The masks are those of the entries. -/
theorem base0_0255_leafM_ok : base0_0255_leafM = base0_0255_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0255_plainE : base0_0255.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0255_inj : Function.Injective base0_0255.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0255_ok : Leaf.okPart base0_0255 [] base0_0255_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0255_chunk0 : Leaf.unkPartM base0_0255_leaf base0_0255_leafM (List.take 32 base0_0255_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0255_chunk1 : Leaf.unkPartM base0_0255_leaf base0_0255_leafM (List.take 32 (List.drop 32 base0_0255_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0255_chunk2 : Leaf.unkPartM base0_0255_leaf base0_0255_leafM (List.take 32 (List.drop 64 base0_0255_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0255_chunk3 : Leaf.unkPartM base0_0255_leaf base0_0255_leafM (List.take 32 (List.drop 96 base0_0255_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0255_chunk4 : Leaf.unkPartM base0_0255_leaf base0_0255_leafM (List.take 32 (List.drop 128 base0_0255_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0255_rest : Leaf.restPart base0_0255 base0_0255_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0255_checked : Leaf.check base0_0255 [] base0_0255_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0255) (ok := base0_0255_leaf) (chunks := [(List.take 32 base0_0255_U), (List.take 32 (List.drop 32 base0_0255_U)), (List.take 32 (List.drop 64 base0_0255_U)), (List.take 32 (List.drop 96 base0_0255_U)), (List.take 32 (List.drop 128 base0_0255_U))]) base0_0255_ok rfl ?_ base0_0255_leafM_ok ?_ base0_0255_rest
  · rw [base0_0255_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0255_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0255_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0255_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0255_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0255_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 256. A private group that is empty is not listed. -/
def base0_0256 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 5}, {1, 5}, {2, 3}, {2, 4}, {3, 4}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 2, 2, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0256_nz : NeZero base0_0256.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0256_U : List (Fin base0_0256.n × Fin base0_0256.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (10 : Fin 14))]

theorem base0_0256_unknowns : base0_0256.unknownList = base0_0256_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0256_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 27), (.pos (.cap 1), 4), (.pos (.cap 2), 6),
    (.pos (.cap 3), 12), (.pos (.cap 4), 10), (.pos (.cap 5), 12),
    (.pos (.cap 6), 2), (.pos (.cap 9), 2), (.pos (.cap 11), 2),
    (.pos (.paircap 2 6), 4), (.pos (.paircap 6 7), 4), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 27),
    (.pos (.impossibleFloor {2, 3} [0, 3, 4, 10]), 27), (.pos (.floor {2, 4} [0, 3, 5, 11]), 4), (.pos (.floor {3, 4} [0, 4, 5, 12]), 4),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 2), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 2), (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7, 8, 9]), 6),
    (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 10]), 4), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 10]), 6), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 11]), 4),
    (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 12]), 4), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10, 11, 12]), 12), (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 9, 11, 13]), 4),
    (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 9, 12, 13]), 2), (.pos (.contact 0 1), 17), (.pos (.contact 0 2), 3),
    (.pos (.contact 0 3), 2), (.pos (.contact 0 4), 3), (.pos (.contact 0 5), 1),
    (.pos (.nosilent 0 7 1 2), 17), (.pos (.pair 1 3 (none : Option (Fin 14))), 6), (.pos (.pair 1 4 (none : Option (Fin 14))), 6),
    (.pos (.pair 1 5 (none : Option (Fin 14))), 4), (.pos (.nosilent 0 10 3 4), 4), (.pos (.sees 0 2 [3, 10, 11]), 1),
    (.pos (.sees 0 4 [5, 11, 12, 13]), 4), (.pos (.sees 0 5 [6, 8, 9, 13]), 17), (.pos (.sees 1 4 [5, 11, 12, 13]), 4),
    (.pos (.sees 3 0 [1, 7, 8]), 4), (.pos (.sees 3 1 [2, 7, 9]), 2), (.pos (.sees 3 5 [6, 8, 9, 13]), 8),
    (.pos (.sees 4 0 [1, 7, 8]), 2), (.pos (.sees 4 1 [2, 7, 9]), 2), (.pos (.sees 4 5 [6, 8, 9, 13]), 8),
    (.pos (.sees 5 0 [1, 7, 8]), 8), (.pos (.sees 5 1 [2, 7, 9]), 4), (.pos (.sees 5 5 [6, 8, 9, 13]), 4),
    (.pos (.sees 11 0 [1, 7, 8]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0256_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [2089], [4145], [143], [151], [967], [1051], [1053], [2093], [4149], [7225], [10861], [12917], [], [], [], [], [], [], [], [], [], [], [3080], [14368], [9024], [14368], [386], [644], [9024], [386], [644], [9024], [386], [644], [9024], [386]]

/-- The masks are those of the entries. -/
theorem base0_0256_leafM_ok : base0_0256_leafM = base0_0256_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0256_plainE : base0_0256.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0256_inj : Function.Injective base0_0256.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0256_ok : Leaf.okPart base0_0256 [] base0_0256_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0256_chunk0 : Leaf.unkPartM base0_0256_leaf base0_0256_leafM (List.take 32 base0_0256_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0256_chunk1 : Leaf.unkPartM base0_0256_leaf base0_0256_leafM (List.take 32 (List.drop 32 base0_0256_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0256_chunk2 : Leaf.unkPartM base0_0256_leaf base0_0256_leafM (List.take 32 (List.drop 64 base0_0256_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0256_chunk3 : Leaf.unkPartM base0_0256_leaf base0_0256_leafM (List.take 32 (List.drop 96 base0_0256_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0256_chunk4 : Leaf.unkPartM base0_0256_leaf base0_0256_leafM (List.take 32 (List.drop 128 base0_0256_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0256_rest : Leaf.restPart base0_0256 base0_0256_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0256_checked : Leaf.check base0_0256 [] base0_0256_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0256) (ok := base0_0256_leaf) (chunks := [(List.take 32 base0_0256_U), (List.take 32 (List.drop 32 base0_0256_U)), (List.take 32 (List.drop 64 base0_0256_U)), (List.take 32 (List.drop 96 base0_0256_U)), (List.take 32 (List.drop 128 base0_0256_U))]) base0_0256_ok rfl ?_ base0_0256_leafM_ok ?_ base0_0256_rest
  · rw [base0_0256_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0256_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0256_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0256_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0256_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0256_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 257. A private group that is empty is not listed. -/
def base0_0257 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 5}, {1, 5}, {2, 3}, {2, 4}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0257_nz : NeZero base0_0257.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0257_U : List (Fin base0_0257.n × Fin base0_0257.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (14 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (13 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (6 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (11 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (10 : Fin 15))]

theorem base0_0257_unknowns : base0_0257.unknownList = base0_0257_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0257_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 3), 2), (.pos (.cap 4), 2),
    (.pos (.cap 5), 2), (.pos (.paircap 10 14), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 4),
    (.pos (.floor {2, 3} [0, 3, 4, 10]), 2), (.pos (.floor {2, 4} [0, 3, 5, 11]), 2), (.pos (.floor {3, 4} [0, 4, 5, 12]), 2),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10, 11, 12]), 2), (.pos (.contact 0 1), 4), (.pos (.contact 0 2), 4),
    (.pos (.nosilent 0 7 1 2), 4), (.pos (.pair 1 3 (none : Option (Fin 15))), 1), (.pos (.pair 1 4 (none : Option (Fin 15))), 2),
    (.pos (.pair 1 5 (none : Option (Fin 15))), 1), (.pos (.pair 2 3 (none : Option (Fin 15))), 1), (.pos (.pair 2 4 (none : Option (Fin 15))), 2),
    (.pos (.sees 0 5 [6, 8, 9, 13, 14]), 4), (.pos (.sees 3 0 [1, 7, 8]), 1), (.pos (.sees 3 1 [2, 7, 9]), 1),
    (.pos (.sees 3 5 [6, 8, 9, 13, 14]), 1), (.pos (.sees 4 5 [6, 8, 9, 13, 14]), 2), (.pos (.sees 5 0 [1, 7, 8]), 1),
    (.pos (.sees 5 1 [2, 7, 9]), 1), (.pos (.sees 5 5 [6, 8, 9, 13, 14]), 1), (.pos (.sees 14 2 [3, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0257_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [1049], [2089], [4145], [7225], [], [], [], [], [], [], [], [], [25408], [386], [644], [25408], [25408], [386], [644], [25408], [3080]]

/-- The masks are those of the entries. -/
theorem base0_0257_leafM_ok : base0_0257_leafM = base0_0257_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0257_plainE : base0_0257.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0257_inj : Function.Injective base0_0257.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0257_ok : Leaf.okPart base0_0257 [] base0_0257_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0257_chunk0 : Leaf.unkPartM base0_0257_leaf base0_0257_leafM (List.take 32 base0_0257_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0257_chunk1 : Leaf.unkPartM base0_0257_leaf base0_0257_leafM (List.take 32 (List.drop 32 base0_0257_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0257_chunk2 : Leaf.unkPartM base0_0257_leaf base0_0257_leafM (List.take 32 (List.drop 64 base0_0257_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0257_chunk3 : Leaf.unkPartM base0_0257_leaf base0_0257_leafM (List.take 32 (List.drop 96 base0_0257_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0257_chunk4 : Leaf.unkPartM base0_0257_leaf base0_0257_leafM (List.take 32 (List.drop 128 base0_0257_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0257_rest : Leaf.restPart base0_0257 base0_0257_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0257_checked : Leaf.check base0_0257 [] base0_0257_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0257) (ok := base0_0257_leaf) (chunks := [(List.take 32 base0_0257_U), (List.take 32 (List.drop 32 base0_0257_U)), (List.take 32 (List.drop 64 base0_0257_U)), (List.take 32 (List.drop 96 base0_0257_U)), (List.take 32 (List.drop 128 base0_0257_U))]) base0_0257_ok rfl ?_ base0_0257_leafM_ok ?_ base0_0257_rest
  · rw [base0_0257_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0257_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0257_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0257_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0257_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0257_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 258. A private group that is empty is not listed. -/
def base0_0258 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 5}, {1, 5}, {2, 4}, {3, 4}, {3, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 2, 3, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0258_nz : NeZero base0_0258.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0258_U : List (Fin base0_0258.n × Fin base0_0258.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((10 : Fin 13), (12 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (6 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (10 : Fin 13))]

theorem base0_0258_unknowns : base0_0258.unknownList = base0_0258_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0258_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 7), (.pos (.cap 1), 2), (.pos (.cap 2), 2),
    (.pos (.cap 4), 2), (.pos (.cap 5), 2), (.pos (.cap 6), 2),
    (.pos (.paircap 3 5), 4), (.pos (.paircap 3 11), 2), (.pos (.paircap 7 11), 2),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 7), (.pos (.impossibleFloor {2, 4} [0, 3, 5, 10]), 7), (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7, 8, 9]), 2),
    (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 10]), 2), (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 8, 12]), 2), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 10]), 2),
    (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 12]), 2), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10, 11]), 2), (.pos (.floor {0, 1, 3, 4} [0, 1, 2, 4, 5, 7, 11]), 2),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.contact 0 4), 1), (.pos (.nosilent 0 7 1 2), 3), (.pos (.sees 0 4 [5, 10, 11]), 1),
    (.pos (.sees 0 5 [6, 8, 9, 12]), 3), (.pos (.sees 5 5 [6, 8, 9, 12]), 2), (.pos (.sees 6 2 [3, 10]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0258_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [967], [1067], [4435], [1069], [4693], [3129], [2231], [], [], [], [], [], [3104], [4928], [4928], [1032]]

/-- The masks are those of the entries. -/
theorem base0_0258_leafM_ok : base0_0258_leafM = base0_0258_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0258_plainE : base0_0258.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0258_inj : Function.Injective base0_0258.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0258_ok : Leaf.okPart base0_0258 [] base0_0258_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0258_chunk0 : Leaf.unkPartM base0_0258_leaf base0_0258_leafM (List.take 32 base0_0258_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0258_chunk1 : Leaf.unkPartM base0_0258_leaf base0_0258_leafM (List.take 32 (List.drop 32 base0_0258_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0258_chunk2 : Leaf.unkPartM base0_0258_leaf base0_0258_leafM (List.take 32 (List.drop 64 base0_0258_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0258_chunk3 : Leaf.unkPartM base0_0258_leaf base0_0258_leafM (List.take 32 (List.drop 96 base0_0258_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0258_rest : Leaf.restPart base0_0258 base0_0258_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0258_checked : Leaf.check base0_0258 [] base0_0258_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0258) (ok := base0_0258_leaf) (chunks := [(List.take 32 base0_0258_U), (List.take 32 (List.drop 32 base0_0258_U)), (List.take 32 (List.drop 64 base0_0258_U)), (List.take 32 (List.drop 96 base0_0258_U))]) base0_0258_ok rfl ?_ base0_0258_leafM_ok ?_ base0_0258_rest
  · rw [base0_0258_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0258_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0258_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0258_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0258_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 259. A private group that is empty is not listed. -/
def base0_0259 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 5}, {1, 5}, {2, 4}, {2, 5}, {3, 4}, {3, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 2, 2, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0259_nz : NeZero base0_0259.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0259_U : List (Fin base0_0259.n × Fin base0_0259.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (10 : Fin 14))]

theorem base0_0259_unknowns : base0_0259.unknownList = base0_0259_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0259_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 5), 2), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2),
    (.pos (.floor {2, 4} [0, 3, 5, 10]), 2), (.pos (.floor {3, 4} [0, 4, 5, 12]), 2), (.pos (.contact 0 1), 2),
    (.pos (.contact 0 2), 2), (.pos (.nosilent 0 7 1 2), 2), (.pos (.pair 1 5 (none : Option (Fin 14))), 1),
    (.pos (.pair 2 5 (none : Option (Fin 14))), 1), (.pos (.sees 0 5 [6, 8, 9, 11, 13]), 2), (.pos (.sees 5 0 [1, 7, 8]), 1),
    (.pos (.sees 5 1 [2, 7, 9]), 1), (.pos (.sees 5 5 [6, 8, 9, 11, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0259_leafM : List (List ℕ) :=
  [[], [], [], [1065], [4145], [], [], [], [], [], [11072], [386], [644], [11072]]

/-- The masks are those of the entries. -/
theorem base0_0259_leafM_ok : base0_0259_leafM = base0_0259_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0259_plainE : base0_0259.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0259_inj : Function.Injective base0_0259.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0259_ok : Leaf.okPart base0_0259 [] base0_0259_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0259_chunk0 : Leaf.unkPartM base0_0259_leaf base0_0259_leafM (List.take 32 base0_0259_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0259_chunk1 : Leaf.unkPartM base0_0259_leaf base0_0259_leafM (List.take 32 (List.drop 32 base0_0259_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0259_chunk2 : Leaf.unkPartM base0_0259_leaf base0_0259_leafM (List.take 32 (List.drop 64 base0_0259_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0259_chunk3 : Leaf.unkPartM base0_0259_leaf base0_0259_leafM (List.take 32 (List.drop 96 base0_0259_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0259_chunk4 : Leaf.unkPartM base0_0259_leaf base0_0259_leafM (List.take 32 (List.drop 128 base0_0259_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0259_rest : Leaf.restPart base0_0259 base0_0259_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0259_checked : Leaf.check base0_0259 [] base0_0259_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0259) (ok := base0_0259_leaf) (chunks := [(List.take 32 base0_0259_U), (List.take 32 (List.drop 32 base0_0259_U)), (List.take 32 (List.drop 64 base0_0259_U)), (List.take 32 (List.drop 96 base0_0259_U)), (List.take 32 (List.drop 128 base0_0259_U))]) base0_0259_ok rfl ?_ base0_0259_leafM_ok ?_ base0_0259_rest
  · rw [base0_0259_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0259_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0259_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0259_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0259_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0259_chunk4

end Erdos151
