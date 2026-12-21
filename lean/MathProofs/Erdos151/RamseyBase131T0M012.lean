import MathProofs.Erdos151.RamseyClassFast

/-! Representatives 240 to 259 of the count triple (8, 16, 36) at 131 edges.
Every representative is a configuration with one leaf whose certificate the kernel
checks in parts: the entries, the unknowns in chunks (by the values of their positions and
the bit masks of their lists), and the remaining conditions. The unknowns are listed once;
the chunks are cuts of that list. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
representative 240. A private group may be empty. -/
def base0_0240 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {1, 2}, {1, 3}, {2, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0240_nz : NeZero base0_0240.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0240_U : List (Fin base0_0240.n × Fin base0_0240.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (10 : Fin 14))]

theorem base0_0240_unknowns : base0_0240.unknownList = base0_0240_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0240_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 2), 2), (.pos (.cap 4), 2),
    (.pos (.cap 5), 3), (.pos (.cap 10), 2), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 4),
    (.pos (.floor {2, 4} [0, 3, 5, 11]), 1), (.pos (.floor {4, 5} [0, 5, 6, 13]), 1), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 8, 10]), 2),
    (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9, 11]), 2), (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 10, 12, 13]), 2), (.pos (.contact 0 1), 2),
    (.pos (.contact 0 3), 1), (.pos (.contact 0 6), 1), (.pos (.nosilent 0 7 1 2), 2),
    (.pos (.pair 1 5 (none : Option (Fin 14))), 1), (.pos (.nosilent 0 9 2 3), 2), (.pos (.sees 0 3 [4, 8, 10, 12]), 2),
    (.pos (.sees 0 4 [5, 11, 13]), 1), (.pos (.sees 4 2 [3, 9, 11]), 2), (.pos (.sees 5 0 [1, 7, 8]), 2),
    (.pos (.sees 5 1 [2, 7, 9, 10]), 1), (.pos (.sees 5 3 [4, 8, 10, 12]), 1), (.pos (.sees 10 2 [3, 9, 11]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0240_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [2089], [8289], [1431], [2605], [13429], [], [], [], [], [], [], [5392], [10272], [2568], [386], [1668], [5392], [2568]]

/-- The masks are those of the entries. -/
theorem base0_0240_leafM_ok : base0_0240_leafM = base0_0240_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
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
representative 241. A private group may be empty. -/
def base0_0241 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {1, 2}, {1, 3}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0241_nz : NeZero base0_0241.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0241_U : List (Fin base0_0241.n × Fin base0_0241.n) :=
  [((0 : Fin 16), (0 : Fin 16)), ((0 : Fin 16), (1 : Fin 16)), ((0 : Fin 16), (2 : Fin 16)), ((0 : Fin 16), (3 : Fin 16)), ((0 : Fin 16), (4 : Fin 16)), ((0 : Fin 16), (5 : Fin 16)), ((0 : Fin 16), (6 : Fin 16)), ((0 : Fin 16), (7 : Fin 16)), ((0 : Fin 16), (8 : Fin 16)), ((0 : Fin 16), (9 : Fin 16)), ((0 : Fin 16), (10 : Fin 16)), ((0 : Fin 16), (11 : Fin 16)), ((0 : Fin 16), (12 : Fin 16)), ((0 : Fin 16), (13 : Fin 16)), ((0 : Fin 16), (14 : Fin 16)), ((0 : Fin 16), (15 : Fin 16)), ((1 : Fin 16), (0 : Fin 16)), ((1 : Fin 16), (2 : Fin 16)), ((1 : Fin 16), (3 : Fin 16)), ((1 : Fin 16), (4 : Fin 16)), ((1 : Fin 16), (5 : Fin 16)), ((1 : Fin 16), (6 : Fin 16)), ((1 : Fin 16), (9 : Fin 16)), ((1 : Fin 16), (10 : Fin 16)), ((1 : Fin 16), (11 : Fin 16)), ((1 : Fin 16), (12 : Fin 16)), ((1 : Fin 16), (13 : Fin 16)), ((1 : Fin 16), (14 : Fin 16)), ((1 : Fin 16), (15 : Fin 16)), ((2 : Fin 16), (0 : Fin 16)), ((2 : Fin 16), (1 : Fin 16)), ((2 : Fin 16), (3 : Fin 16)), ((2 : Fin 16), (4 : Fin 16)), ((2 : Fin 16), (5 : Fin 16)), ((2 : Fin 16), (6 : Fin 16)), ((2 : Fin 16), (8 : Fin 16)), ((2 : Fin 16), (11 : Fin 16)), ((2 : Fin 16), (12 : Fin 16)), ((2 : Fin 16), (13 : Fin 16)), ((2 : Fin 16), (14 : Fin 16)), ((2 : Fin 16), (15 : Fin 16)), ((3 : Fin 16), (0 : Fin 16)), ((3 : Fin 16), (1 : Fin 16)), ((3 : Fin 16), (2 : Fin 16)), ((3 : Fin 16), (4 : Fin 16)), ((3 : Fin 16), (5 : Fin 16)), ((3 : Fin 16), (6 : Fin 16)), ((3 : Fin 16), (7 : Fin 16)), ((3 : Fin 16), (8 : Fin 16)), ((3 : Fin 16), (10 : Fin 16)), ((3 : Fin 16), (13 : Fin 16)), ((3 : Fin 16), (14 : Fin 16)), ((3 : Fin 16), (15 : Fin 16)), ((4 : Fin 16), (0 : Fin 16)), ((4 : Fin 16), (1 : Fin 16)), ((4 : Fin 16), (2 : Fin 16)), ((4 : Fin 16), (3 : Fin 16)), ((4 : Fin 16), (5 : Fin 16)), ((4 : Fin 16), (6 : Fin 16)), ((4 : Fin 16), (7 : Fin 16)), ((4 : Fin 16), (9 : Fin 16)), ((4 : Fin 16), (11 : Fin 16)), ((4 : Fin 16), (12 : Fin 16)), ((4 : Fin 16), (15 : Fin 16)), ((5 : Fin 16), (0 : Fin 16)), ((5 : Fin 16), (1 : Fin 16)), ((5 : Fin 16), (2 : Fin 16)), ((5 : Fin 16), (3 : Fin 16)), ((5 : Fin 16), (4 : Fin 16)), ((5 : Fin 16), (6 : Fin 16)), ((5 : Fin 16), (7 : Fin 16)), ((5 : Fin 16), (8 : Fin 16)), ((5 : Fin 16), (9 : Fin 16)), ((5 : Fin 16), (10 : Fin 16)), ((5 : Fin 16), (12 : Fin 16)), ((5 : Fin 16), (14 : Fin 16)), ((6 : Fin 16), (0 : Fin 16)), ((6 : Fin 16), (1 : Fin 16)), ((6 : Fin 16), (2 : Fin 16)), ((6 : Fin 16), (3 : Fin 16)), ((6 : Fin 16), (4 : Fin 16)), ((6 : Fin 16), (5 : Fin 16)), ((6 : Fin 16), (7 : Fin 16)), ((6 : Fin 16), (8 : Fin 16)), ((6 : Fin 16), (9 : Fin 16)), ((6 : Fin 16), (10 : Fin 16)), ((6 : Fin 16), (11 : Fin 16)), ((6 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (0 : Fin 16)), ((7 : Fin 16), (3 : Fin 16)), ((7 : Fin 16), (4 : Fin 16)), ((7 : Fin 16), (5 : Fin 16)), ((7 : Fin 16), (6 : Fin 16)), ((7 : Fin 16), (11 : Fin 16)), ((7 : Fin 16), (12 : Fin 16)), ((7 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (14 : Fin 16)), ((7 : Fin 16), (15 : Fin 16)), ((8 : Fin 16), (0 : Fin 16)), ((8 : Fin 16), (2 : Fin 16)), ((8 : Fin 16), (3 : Fin 16)), ((8 : Fin 16), (5 : Fin 16)), ((8 : Fin 16), (6 : Fin 16)), ((8 : Fin 16), (9 : Fin 16)), ((8 : Fin 16), (11 : Fin 16)), ((8 : Fin 16), (12 : Fin 16)), ((8 : Fin 16), (15 : Fin 16)), ((9 : Fin 16), (0 : Fin 16)), ((9 : Fin 16), (1 : Fin 16)), ((9 : Fin 16), (4 : Fin 16)), ((9 : Fin 16), (5 : Fin 16)), ((9 : Fin 16), (6 : Fin 16)), ((9 : Fin 16), (8 : Fin 16)), ((9 : Fin 16), (13 : Fin 16)), ((9 : Fin 16), (14 : Fin 16)), ((9 : Fin 16), (15 : Fin 16)), ((10 : Fin 16), (0 : Fin 16)), ((10 : Fin 16), (1 : Fin 16)), ((10 : Fin 16), (3 : Fin 16)), ((10 : Fin 16), (5 : Fin 16)), ((10 : Fin 16), (6 : Fin 16)), ((10 : Fin 16), (11 : Fin 16)), ((10 : Fin 16), (12 : Fin 16)), ((10 : Fin 16), (15 : Fin 16)), ((11 : Fin 16), (0 : Fin 16)), ((11 : Fin 16), (1 : Fin 16)), ((11 : Fin 16), (2 : Fin 16)), ((11 : Fin 16), (4 : Fin 16)), ((11 : Fin 16), (6 : Fin 16)), ((11 : Fin 16), (7 : Fin 16)), ((11 : Fin 16), (8 : Fin 16)), ((11 : Fin 16), (10 : Fin 16)), ((11 : Fin 16), (14 : Fin 16)), ((12 : Fin 16), (0 : Fin 16)), ((12 : Fin 16), (1 : Fin 16)), ((12 : Fin 16), (2 : Fin 16)), ((12 : Fin 16), (4 : Fin 16)), ((12 : Fin 16), (5 : Fin 16)), ((12 : Fin 16), (7 : Fin 16)), ((12 : Fin 16), (8 : Fin 16)), ((12 : Fin 16), (10 : Fin 16)), ((12 : Fin 16), (13 : Fin 16)), ((13 : Fin 16), (0 : Fin 16)), ((13 : Fin 16), (1 : Fin 16)), ((13 : Fin 16), (2 : Fin 16)), ((13 : Fin 16), (3 : Fin 16)), ((13 : Fin 16), (6 : Fin 16)), ((13 : Fin 16), (7 : Fin 16)), ((13 : Fin 16), (9 : Fin 16)), ((13 : Fin 16), (12 : Fin 16)), ((14 : Fin 16), (0 : Fin 16)), ((14 : Fin 16), (1 : Fin 16)), ((14 : Fin 16), (2 : Fin 16)), ((14 : Fin 16), (3 : Fin 16)), ((14 : Fin 16), (5 : Fin 16)), ((14 : Fin 16), (7 : Fin 16)), ((14 : Fin 16), (9 : Fin 16)), ((14 : Fin 16), (11 : Fin 16)), ((15 : Fin 16), (0 : Fin 16)), ((15 : Fin 16), (1 : Fin 16)), ((15 : Fin 16), (2 : Fin 16)), ((15 : Fin 16), (3 : Fin 16)), ((15 : Fin 16), (4 : Fin 16)), ((15 : Fin 16), (7 : Fin 16)), ((15 : Fin 16), (8 : Fin 16)), ((15 : Fin 16), (9 : Fin 16)), ((15 : Fin 16), (10 : Fin 16))]

theorem base0_0241_unknowns : base0_0241.unknownList = base0_0241_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0241_leaf : List (Row 16 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 3), 1), (.pos (.cap 4), 1), (.pos (.cap 5), 1),
    (.pos (.cap 6), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 4), (.pos (.floor {2, 4} [0, 3, 5, 11]), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 9]), 1), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 8, 10]), 1), (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 8, 13]), 1),
    (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 9, 12]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 10, 14]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 11, 12, 15]), 1),
    (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 13, 14, 15]), 1), (.pos (.contact 0 1), 2), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.pair 1 3 (none : Option (Fin 16))), 1), (.pos (.nosilent 0 8 1 4), 1), (.pos (.pair 1 5 (none : Option (Fin 16))), 1),
    (.pos (.sees 0 1 [2, 7, 9, 10]), 1), (.pos (.sees 0 2 [3, 9, 11, 12]), 1), (.pos (.sees 0 3 [4, 8, 10, 13, 14]), 1),
    (.pos (.sees 0 4 [5, 11, 13, 15]), 1), (.pos (.sees 0 5 [6, 12, 14, 15]), 1), (.pos (.sees 1 5 [6, 12, 14, 15]), 1),
    (.pos (.sees 2 4 [5, 11, 13, 15]), 1), (.pos (.sees 3 3 [4, 8, 10, 13, 14]), 1), (.pos (.sees 4 2 [3, 9, 11, 12]), 1),
    (.pos (.sees 5 1 [2, 7, 9, 10]), 1), (.pos (.sees 6 0 [1, 7, 8]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0241_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [2089], [655], [1431], [8499], [4685], [17493], [39017], [57457], [], [], [], [], [], [1668], [6664], [25872], [43040], [53312], [53312], [43040], [25872], [6664], [1668], [386]]

/-- The masks are those of the entries. -/
theorem base0_0241_leafM_ok : base0_0241_leafM = base0_0241_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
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
representative 242. A private group may be empty. -/
def base0_0242 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {1, 2}, {1, 4}, {2, 3}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 2, 1, 3], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0242_nz : NeZero base0_0242.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0242_U : List (Fin base0_0242.n × Fin base0_0242.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((11 : Fin 14), (13 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (11 : Fin 14))]

theorem base0_0242_unknowns : base0_0242.unknownList = base0_0242_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0242_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 5 6), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.floor {4, 5} [0, 5, 6, 13]), 1), (.pos (.contact 0 1), 1),
    (.pos (.sees 0 1 [2, 7, 9, 10]), 1), (.pos (.sees 0 3 [4, 8, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0242_leafM : List (List ℕ) :=
  [[], [], [9], [], [8289], [], [1668], [6416]]

/-- The masks are those of the entries. -/
theorem base0_0242_leafM_ok : base0_0242_leafM = base0_0242_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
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
representative 243. A private group may be empty. -/
def base0_0243 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {1, 2}, {1, 4}, {2, 3}, {2, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0243_nz : NeZero base0_0243.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0243_U : List (Fin base0_0243.n × Fin base0_0243.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((11 : Fin 15), (14 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (6 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (13 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (12 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (11 : Fin 15))]

theorem base0_0243_unknowns : base0_0243.unknownList = base0_0243_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0243_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {1} [0, 2]), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 6), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 9 2 3), 1), (.pos (.sees 0 3 [4, 8, 11, 13]), 1),
    (.pos (.sees 0 4 [5, 10, 12, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0243_leafM : List (List ℕ) :=
  [[], [5], [9], [], [], [], [], [], [10512], [21536]]

/-- The masks are those of the entries. -/
theorem base0_0243_leafM_ok : base0_0243_leafM = base0_0243_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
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
representative 244. A private group may be empty. -/
def base0_0244 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {1, 2}, {1, 4}, {2, 3}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0244_nz : NeZero base0_0244.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0244_U : List (Fin base0_0244.n × Fin base0_0244.n) :=
  [((0 : Fin 16), (0 : Fin 16)), ((0 : Fin 16), (1 : Fin 16)), ((0 : Fin 16), (2 : Fin 16)), ((0 : Fin 16), (3 : Fin 16)), ((0 : Fin 16), (4 : Fin 16)), ((0 : Fin 16), (5 : Fin 16)), ((0 : Fin 16), (6 : Fin 16)), ((0 : Fin 16), (7 : Fin 16)), ((0 : Fin 16), (8 : Fin 16)), ((0 : Fin 16), (9 : Fin 16)), ((0 : Fin 16), (10 : Fin 16)), ((0 : Fin 16), (11 : Fin 16)), ((0 : Fin 16), (12 : Fin 16)), ((0 : Fin 16), (13 : Fin 16)), ((0 : Fin 16), (14 : Fin 16)), ((0 : Fin 16), (15 : Fin 16)), ((1 : Fin 16), (0 : Fin 16)), ((1 : Fin 16), (2 : Fin 16)), ((1 : Fin 16), (3 : Fin 16)), ((1 : Fin 16), (4 : Fin 16)), ((1 : Fin 16), (5 : Fin 16)), ((1 : Fin 16), (6 : Fin 16)), ((1 : Fin 16), (9 : Fin 16)), ((1 : Fin 16), (10 : Fin 16)), ((1 : Fin 16), (11 : Fin 16)), ((1 : Fin 16), (12 : Fin 16)), ((1 : Fin 16), (13 : Fin 16)), ((1 : Fin 16), (14 : Fin 16)), ((1 : Fin 16), (15 : Fin 16)), ((2 : Fin 16), (0 : Fin 16)), ((2 : Fin 16), (1 : Fin 16)), ((2 : Fin 16), (3 : Fin 16)), ((2 : Fin 16), (4 : Fin 16)), ((2 : Fin 16), (5 : Fin 16)), ((2 : Fin 16), (6 : Fin 16)), ((2 : Fin 16), (8 : Fin 16)), ((2 : Fin 16), (11 : Fin 16)), ((2 : Fin 16), (12 : Fin 16)), ((2 : Fin 16), (13 : Fin 16)), ((2 : Fin 16), (14 : Fin 16)), ((2 : Fin 16), (15 : Fin 16)), ((3 : Fin 16), (0 : Fin 16)), ((3 : Fin 16), (1 : Fin 16)), ((3 : Fin 16), (2 : Fin 16)), ((3 : Fin 16), (4 : Fin 16)), ((3 : Fin 16), (5 : Fin 16)), ((3 : Fin 16), (6 : Fin 16)), ((3 : Fin 16), (7 : Fin 16)), ((3 : Fin 16), (8 : Fin 16)), ((3 : Fin 16), (10 : Fin 16)), ((3 : Fin 16), (13 : Fin 16)), ((3 : Fin 16), (14 : Fin 16)), ((3 : Fin 16), (15 : Fin 16)), ((4 : Fin 16), (0 : Fin 16)), ((4 : Fin 16), (1 : Fin 16)), ((4 : Fin 16), (2 : Fin 16)), ((4 : Fin 16), (3 : Fin 16)), ((4 : Fin 16), (5 : Fin 16)), ((4 : Fin 16), (6 : Fin 16)), ((4 : Fin 16), (7 : Fin 16)), ((4 : Fin 16), (9 : Fin 16)), ((4 : Fin 16), (10 : Fin 16)), ((4 : Fin 16), (12 : Fin 16)), ((4 : Fin 16), (15 : Fin 16)), ((5 : Fin 16), (0 : Fin 16)), ((5 : Fin 16), (1 : Fin 16)), ((5 : Fin 16), (2 : Fin 16)), ((5 : Fin 16), (3 : Fin 16)), ((5 : Fin 16), (4 : Fin 16)), ((5 : Fin 16), (6 : Fin 16)), ((5 : Fin 16), (7 : Fin 16)), ((5 : Fin 16), (8 : Fin 16)), ((5 : Fin 16), (9 : Fin 16)), ((5 : Fin 16), (11 : Fin 16)), ((5 : Fin 16), (12 : Fin 16)), ((5 : Fin 16), (14 : Fin 16)), ((6 : Fin 16), (0 : Fin 16)), ((6 : Fin 16), (1 : Fin 16)), ((6 : Fin 16), (2 : Fin 16)), ((6 : Fin 16), (3 : Fin 16)), ((6 : Fin 16), (4 : Fin 16)), ((6 : Fin 16), (5 : Fin 16)), ((6 : Fin 16), (7 : Fin 16)), ((6 : Fin 16), (8 : Fin 16)), ((6 : Fin 16), (9 : Fin 16)), ((6 : Fin 16), (10 : Fin 16)), ((6 : Fin 16), (11 : Fin 16)), ((6 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (0 : Fin 16)), ((7 : Fin 16), (3 : Fin 16)), ((7 : Fin 16), (4 : Fin 16)), ((7 : Fin 16), (5 : Fin 16)), ((7 : Fin 16), (6 : Fin 16)), ((7 : Fin 16), (11 : Fin 16)), ((7 : Fin 16), (12 : Fin 16)), ((7 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (14 : Fin 16)), ((7 : Fin 16), (15 : Fin 16)), ((8 : Fin 16), (0 : Fin 16)), ((8 : Fin 16), (2 : Fin 16)), ((8 : Fin 16), (3 : Fin 16)), ((8 : Fin 16), (5 : Fin 16)), ((8 : Fin 16), (6 : Fin 16)), ((8 : Fin 16), (9 : Fin 16)), ((8 : Fin 16), (10 : Fin 16)), ((8 : Fin 16), (12 : Fin 16)), ((8 : Fin 16), (15 : Fin 16)), ((9 : Fin 16), (0 : Fin 16)), ((9 : Fin 16), (1 : Fin 16)), ((9 : Fin 16), (4 : Fin 16)), ((9 : Fin 16), (5 : Fin 16)), ((9 : Fin 16), (6 : Fin 16)), ((9 : Fin 16), (8 : Fin 16)), ((9 : Fin 16), (13 : Fin 16)), ((9 : Fin 16), (14 : Fin 16)), ((9 : Fin 16), (15 : Fin 16)), ((10 : Fin 16), (0 : Fin 16)), ((10 : Fin 16), (1 : Fin 16)), ((10 : Fin 16), (3 : Fin 16)), ((10 : Fin 16), (4 : Fin 16)), ((10 : Fin 16), (6 : Fin 16)), ((10 : Fin 16), (8 : Fin 16)), ((10 : Fin 16), (11 : Fin 16)), ((10 : Fin 16), (12 : Fin 16)), ((10 : Fin 16), (14 : Fin 16)), ((11 : Fin 16), (0 : Fin 16)), ((11 : Fin 16), (1 : Fin 16)), ((11 : Fin 16), (2 : Fin 16)), ((11 : Fin 16), (5 : Fin 16)), ((11 : Fin 16), (6 : Fin 16)), ((11 : Fin 16), (7 : Fin 16)), ((11 : Fin 16), (10 : Fin 16)), ((11 : Fin 16), (15 : Fin 16)), ((12 : Fin 16), (0 : Fin 16)), ((12 : Fin 16), (1 : Fin 16)), ((12 : Fin 16), (2 : Fin 16)), ((12 : Fin 16), (4 : Fin 16)), ((12 : Fin 16), (5 : Fin 16)), ((12 : Fin 16), (7 : Fin 16)), ((12 : Fin 16), (8 : Fin 16)), ((12 : Fin 16), (10 : Fin 16)), ((12 : Fin 16), (13 : Fin 16)), ((13 : Fin 16), (0 : Fin 16)), ((13 : Fin 16), (1 : Fin 16)), ((13 : Fin 16), (2 : Fin 16)), ((13 : Fin 16), (3 : Fin 16)), ((13 : Fin 16), (6 : Fin 16)), ((13 : Fin 16), (7 : Fin 16)), ((13 : Fin 16), (9 : Fin 16)), ((13 : Fin 16), (12 : Fin 16)), ((14 : Fin 16), (0 : Fin 16)), ((14 : Fin 16), (1 : Fin 16)), ((14 : Fin 16), (2 : Fin 16)), ((14 : Fin 16), (3 : Fin 16)), ((14 : Fin 16), (5 : Fin 16)), ((14 : Fin 16), (7 : Fin 16)), ((14 : Fin 16), (9 : Fin 16)), ((14 : Fin 16), (10 : Fin 16)), ((15 : Fin 16), (0 : Fin 16)), ((15 : Fin 16), (1 : Fin 16)), ((15 : Fin 16), (2 : Fin 16)), ((15 : Fin 16), (3 : Fin 16)), ((15 : Fin 16), (4 : Fin 16)), ((15 : Fin 16), (7 : Fin 16)), ((15 : Fin 16), (8 : Fin 16)), ((15 : Fin 16), (9 : Fin 16)), ((15 : Fin 16), (11 : Fin 16))]

theorem base0_0244_unknowns : base0_0244.unknownList = base0_0244_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0244_leaf : List (Row 16 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.cap 4), 1), (.pos (.cap 5), 1), (.pos (.cap 6), 1),
    (.pos (.paircap 9 13), 1), (.pos (.paircap 10 11), 1), (.pos (.floor {1} [0, 2]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 4), (.pos (.floor {1, 2} [0, 2, 3, 9]), 1), (.pos (.floor {1, 4} [0, 2, 5, 10]), 1),
    (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 8]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 12, 14]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12, 15]), 1),
    (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 13, 14, 15]), 1), (.pos (.floor {1, 2, 3, 4} [0, 2, 3, 4, 5, 9, 10, 11, 13]), 1), (.pos (.contact 0 1), 3),
    (.pos (.contact 0 6), 1), (.pos (.nosilent 0 7 1 2), 3), (.pos (.nosilent 0 8 1 4), 2),
    (.pos (.pair 1 6 (none : Option (Fin 16))), 1), (.pos (.nosilent 0 9 2 3), 1), (.pos (.sees 0 2 [3, 9, 11, 12]), 1),
    (.pos (.sees 0 3 [4, 8, 11, 13, 14]), 1), (.pos (.sees 0 4 [5, 10, 13, 15]), 1), (.pos (.sees 0 5 [6, 12, 14, 15]), 1),
    (.pos (.sees 2 5 [6, 12, 14, 15]), 1), (.pos (.sees 3 0 [1, 7, 8]), 1), (.pos (.sees 5 0 [1, 7, 8]), 1),
    (.pos (.sees 6 1 [2, 7, 9, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0244_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [5], [], [525], [1061], [407], [22617], [36969], [57457], [11837], [], [], [], [], [], [], [6664], [26896], [42016], [53312], [53312], [386], [386], [1668]]

/-- The masks are those of the entries. -/
theorem base0_0244_leafM_ok : base0_0244_leafM = base0_0244_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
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
representative 245. A private group may be empty. -/
def base0_0245 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {1, 2}, {1, 4}, {2, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 2, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0245_nz : NeZero base0_0245.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0245_U : List (Fin base0_0245.n × Fin base0_0245.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base0_0245_unknowns : base0_0245.unknownList = base0_0245_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0245_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 4 6), 1), (.pos (.floor {1} [0, 2]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.floor {3, 5} [0, 4, 6, 12]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 1 4), 1),
    (.pos (.nosilent 0 9 2 3), 1), (.pos (.sees 0 4 [5, 10, 11, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0245_leafM : List (List ℕ) :=
  [[], [], [5], [], [4177], [], [], [], [], [], [11296]]

/-- The masks are those of the entries. -/
theorem base0_0245_leafM_ok : base0_0245_leafM = base0_0245_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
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
representative 246. A private group may be empty. -/
def base0_0246 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {1, 2}, {1, 4}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0246_nz : NeZero base0_0246.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0246_U : List (Fin base0_0246.n × Fin base0_0246.n) :=
  [((0 : Fin 16), (0 : Fin 16)), ((0 : Fin 16), (1 : Fin 16)), ((0 : Fin 16), (2 : Fin 16)), ((0 : Fin 16), (3 : Fin 16)), ((0 : Fin 16), (4 : Fin 16)), ((0 : Fin 16), (5 : Fin 16)), ((0 : Fin 16), (6 : Fin 16)), ((0 : Fin 16), (7 : Fin 16)), ((0 : Fin 16), (8 : Fin 16)), ((0 : Fin 16), (9 : Fin 16)), ((0 : Fin 16), (10 : Fin 16)), ((0 : Fin 16), (11 : Fin 16)), ((0 : Fin 16), (12 : Fin 16)), ((0 : Fin 16), (13 : Fin 16)), ((0 : Fin 16), (14 : Fin 16)), ((0 : Fin 16), (15 : Fin 16)), ((1 : Fin 16), (0 : Fin 16)), ((1 : Fin 16), (2 : Fin 16)), ((1 : Fin 16), (3 : Fin 16)), ((1 : Fin 16), (4 : Fin 16)), ((1 : Fin 16), (5 : Fin 16)), ((1 : Fin 16), (6 : Fin 16)), ((1 : Fin 16), (9 : Fin 16)), ((1 : Fin 16), (10 : Fin 16)), ((1 : Fin 16), (11 : Fin 16)), ((1 : Fin 16), (12 : Fin 16)), ((1 : Fin 16), (13 : Fin 16)), ((1 : Fin 16), (14 : Fin 16)), ((1 : Fin 16), (15 : Fin 16)), ((2 : Fin 16), (0 : Fin 16)), ((2 : Fin 16), (1 : Fin 16)), ((2 : Fin 16), (3 : Fin 16)), ((2 : Fin 16), (4 : Fin 16)), ((2 : Fin 16), (5 : Fin 16)), ((2 : Fin 16), (6 : Fin 16)), ((2 : Fin 16), (8 : Fin 16)), ((2 : Fin 16), (11 : Fin 16)), ((2 : Fin 16), (12 : Fin 16)), ((2 : Fin 16), (13 : Fin 16)), ((2 : Fin 16), (14 : Fin 16)), ((2 : Fin 16), (15 : Fin 16)), ((3 : Fin 16), (0 : Fin 16)), ((3 : Fin 16), (1 : Fin 16)), ((3 : Fin 16), (2 : Fin 16)), ((3 : Fin 16), (4 : Fin 16)), ((3 : Fin 16), (5 : Fin 16)), ((3 : Fin 16), (6 : Fin 16)), ((3 : Fin 16), (7 : Fin 16)), ((3 : Fin 16), (8 : Fin 16)), ((3 : Fin 16), (10 : Fin 16)), ((3 : Fin 16), (13 : Fin 16)), ((3 : Fin 16), (14 : Fin 16)), ((3 : Fin 16), (15 : Fin 16)), ((4 : Fin 16), (0 : Fin 16)), ((4 : Fin 16), (1 : Fin 16)), ((4 : Fin 16), (2 : Fin 16)), ((4 : Fin 16), (3 : Fin 16)), ((4 : Fin 16), (5 : Fin 16)), ((4 : Fin 16), (6 : Fin 16)), ((4 : Fin 16), (7 : Fin 16)), ((4 : Fin 16), (9 : Fin 16)), ((4 : Fin 16), (10 : Fin 16)), ((4 : Fin 16), (11 : Fin 16)), ((4 : Fin 16), (12 : Fin 16)), ((4 : Fin 16), (15 : Fin 16)), ((5 : Fin 16), (0 : Fin 16)), ((5 : Fin 16), (1 : Fin 16)), ((5 : Fin 16), (2 : Fin 16)), ((5 : Fin 16), (3 : Fin 16)), ((5 : Fin 16), (4 : Fin 16)), ((5 : Fin 16), (6 : Fin 16)), ((5 : Fin 16), (7 : Fin 16)), ((5 : Fin 16), (8 : Fin 16)), ((5 : Fin 16), (9 : Fin 16)), ((5 : Fin 16), (12 : Fin 16)), ((5 : Fin 16), (14 : Fin 16)), ((6 : Fin 16), (0 : Fin 16)), ((6 : Fin 16), (1 : Fin 16)), ((6 : Fin 16), (2 : Fin 16)), ((6 : Fin 16), (3 : Fin 16)), ((6 : Fin 16), (4 : Fin 16)), ((6 : Fin 16), (5 : Fin 16)), ((6 : Fin 16), (7 : Fin 16)), ((6 : Fin 16), (8 : Fin 16)), ((6 : Fin 16), (9 : Fin 16)), ((6 : Fin 16), (10 : Fin 16)), ((6 : Fin 16), (11 : Fin 16)), ((6 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (0 : Fin 16)), ((7 : Fin 16), (3 : Fin 16)), ((7 : Fin 16), (4 : Fin 16)), ((7 : Fin 16), (5 : Fin 16)), ((7 : Fin 16), (6 : Fin 16)), ((7 : Fin 16), (11 : Fin 16)), ((7 : Fin 16), (12 : Fin 16)), ((7 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (14 : Fin 16)), ((7 : Fin 16), (15 : Fin 16)), ((8 : Fin 16), (0 : Fin 16)), ((8 : Fin 16), (2 : Fin 16)), ((8 : Fin 16), (3 : Fin 16)), ((8 : Fin 16), (5 : Fin 16)), ((8 : Fin 16), (6 : Fin 16)), ((8 : Fin 16), (9 : Fin 16)), ((8 : Fin 16), (10 : Fin 16)), ((8 : Fin 16), (11 : Fin 16)), ((8 : Fin 16), (12 : Fin 16)), ((8 : Fin 16), (15 : Fin 16)), ((9 : Fin 16), (0 : Fin 16)), ((9 : Fin 16), (1 : Fin 16)), ((9 : Fin 16), (4 : Fin 16)), ((9 : Fin 16), (5 : Fin 16)), ((9 : Fin 16), (6 : Fin 16)), ((9 : Fin 16), (8 : Fin 16)), ((9 : Fin 16), (13 : Fin 16)), ((9 : Fin 16), (14 : Fin 16)), ((9 : Fin 16), (15 : Fin 16)), ((10 : Fin 16), (0 : Fin 16)), ((10 : Fin 16), (1 : Fin 16)), ((10 : Fin 16), (3 : Fin 16)), ((10 : Fin 16), (4 : Fin 16)), ((10 : Fin 16), (6 : Fin 16)), ((10 : Fin 16), (8 : Fin 16)), ((10 : Fin 16), (12 : Fin 16)), ((10 : Fin 16), (14 : Fin 16)), ((11 : Fin 16), (0 : Fin 16)), ((11 : Fin 16), (1 : Fin 16)), ((11 : Fin 16), (2 : Fin 16)), ((11 : Fin 16), (4 : Fin 16)), ((11 : Fin 16), (6 : Fin 16)), ((11 : Fin 16), (7 : Fin 16)), ((11 : Fin 16), (8 : Fin 16)), ((11 : Fin 16), (14 : Fin 16)), ((12 : Fin 16), (0 : Fin 16)), ((12 : Fin 16), (1 : Fin 16)), ((12 : Fin 16), (2 : Fin 16)), ((12 : Fin 16), (4 : Fin 16)), ((12 : Fin 16), (5 : Fin 16)), ((12 : Fin 16), (7 : Fin 16)), ((12 : Fin 16), (8 : Fin 16)), ((12 : Fin 16), (10 : Fin 16)), ((12 : Fin 16), (13 : Fin 16)), ((13 : Fin 16), (0 : Fin 16)), ((13 : Fin 16), (1 : Fin 16)), ((13 : Fin 16), (2 : Fin 16)), ((13 : Fin 16), (3 : Fin 16)), ((13 : Fin 16), (6 : Fin 16)), ((13 : Fin 16), (7 : Fin 16)), ((13 : Fin 16), (9 : Fin 16)), ((13 : Fin 16), (12 : Fin 16)), ((14 : Fin 16), (0 : Fin 16)), ((14 : Fin 16), (1 : Fin 16)), ((14 : Fin 16), (2 : Fin 16)), ((14 : Fin 16), (3 : Fin 16)), ((14 : Fin 16), (5 : Fin 16)), ((14 : Fin 16), (7 : Fin 16)), ((14 : Fin 16), (9 : Fin 16)), ((14 : Fin 16), (10 : Fin 16)), ((14 : Fin 16), (11 : Fin 16)), ((15 : Fin 16), (0 : Fin 16)), ((15 : Fin 16), (1 : Fin 16)), ((15 : Fin 16), (2 : Fin 16)), ((15 : Fin 16), (3 : Fin 16)), ((15 : Fin 16), (4 : Fin 16)), ((15 : Fin 16), (7 : Fin 16)), ((15 : Fin 16), (8 : Fin 16)), ((15 : Fin 16), (9 : Fin 16))]

theorem base0_0246_unknowns : base0_0246.unknownList = base0_0246_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0246_leaf : List (Row 16 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.cap 4), 1), (.pos (.cap 5), 1), (.pos (.paircap 8 15), 1),
    (.pos (.paircap 9 15), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 3), (.pos (.floor {1, 2} [0, 2, 3, 9]), 1),
    (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 8]), 1), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9, 10, 11]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 10, 13]), 1),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 11, 13]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 12, 14]), 1), (.pos (.contact 0 1), 2),
    (.pos (.nosilent 0 7 1 2), 2), (.pos (.nosilent 0 8 1 4), 2), (.pos (.nosilent 0 9 2 3), 1),
    (.pos (.sees 0 4 [5, 10, 11, 13, 15]), 1), (.pos (.sees 0 5 [6, 12, 14, 15]), 2), (.pos (.sees 2 5 [6, 12, 14, 15]), 1),
    (.pos (.sees 3 0 [1, 7, 8]), 1), (.pos (.sees 5 0 [1, 7, 8]), 1), (.pos (.sees 5 5 [6, 12, 14, 15]), 1),
    (.pos (.sees 15 2 [3, 9, 11, 12]), 1), (.pos (.sees 15 3 [4, 8, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0246_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [525], [407], [3629], [9269], [10297], [20569], [], [], [], [], [44064], [53312], [53312], [386], [386], [53312], [6664], [24848]]

/-- The masks are those of the entries. -/
theorem base0_0246_leafM_ok : base0_0246_leafM = base0_0246_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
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

/-- The multipliers give nonpositive combined coefficients on chunk 5. -/
theorem base0_0246_chunk5 : Leaf.unkPartM base0_0246_leaf base0_0246_leafM (List.take 32 (List.drop 160 base0_0246_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0246_rest : Leaf.restPart base0_0246 base0_0246_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0246_checked : Leaf.check base0_0246 [] base0_0246_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0246) (ok := base0_0246_leaf) (chunks := [(List.take 32 base0_0246_U), (List.take 32 (List.drop 32 base0_0246_U)), (List.take 32 (List.drop 64 base0_0246_U)), (List.take 32 (List.drop 96 base0_0246_U)), (List.take 32 (List.drop 128 base0_0246_U)), (List.take 32 (List.drop 160 base0_0246_U))]) base0_0246_ok rfl ?_ base0_0246_leafM_ok ?_ base0_0246_rest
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
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0246_chunk4
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0246_chunk5

/-- The labels, the sizes of their classes and the ordered edge total of
representative 247. A private group may be empty. -/
def base0_0247 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {1, 2}, {1, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0247_nz : NeZero base0_0247.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0247_U : List (Fin base0_0247.n × Fin base0_0247.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((11 : Fin 15), (12 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (6 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (11 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (9 : Fin 15))]

theorem base0_0247_unknowns : base0_0247.unknownList = base0_0247_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0247_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 7), (.pos (.cap 2), 2), (.pos (.cap 3), 2),
    (.pos (.cap 4), 2), (.pos (.cap 5), 1), (.pos (.cap 6), 1),
    (.pos (.paircap 3 6), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 7), (.pos (.floor {1, 2} [0, 2, 3, 9]), 4),
    (.pos (.floor {1, 4} [0, 2, 5, 10]), 1), (.pos (.floor {2, 5} [0, 3, 6, 11]), 2), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 8]), 2),
    (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 10, 12]), 2), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 13]), 2), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 12, 13, 14]), 1),
    (.pos (.contact 0 1), 5), (.pos (.contact 0 3), 1), (.pos (.contact 0 4), 1),
    (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 5), (.pos (.nosilent 0 8 1 4), 4),
    (.pos (.pair 1 6 (none : Option (Fin 15))), 1), (.pos (.nosilent 0 9 2 3), 3), (.pos (.pair 3 4 (none : Option (Fin 15))), 2),
    (.pos (.pair 5 6 (some 14 : Option (Fin 15))), 1), (.pos (.sees 0 3 [4, 8, 12, 13]), 1), (.pos (.sees 0 4 [5, 10, 12, 14]), 3),
    (.pos (.sees 0 5 [6, 11, 13, 14]), 3), (.pos (.sees 2 5 [6, 11, 13, 14]), 2), (.pos (.sees 3 0 [1, 7, 8]), 2),
    (.pos (.sees 3 4 [5, 10, 12, 14]), 2), (.pos (.sees 5 0 [1, 7, 8]), 1), (.pos (.sees 5 2 [3, 9, 11]), 1),
    (.pos (.sees 6 1 [2, 7, 9, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0247_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [525], [1061], [2121], [407], [5173], [10329], [28785], [], [], [], [], [], [], [], [], [], [], [12560], [21536], [26688], [26688], [386], [21536], [386], [2568], [1668]]

/-- The masks are those of the entries. -/
theorem base0_0247_leafM_ok : base0_0247_leafM = base0_0247_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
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
representative 248. A private group may be empty. -/
def base0_0248 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {1, 3}, {2, 3}, {2, 4}, {2, 5}, {4, 5}],
   [8, 4, 3, 3, 2, 2, 2, 1, 1, 2, 1, 1, 1, 3], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0248_nz : NeZero base0_0248.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0248_U : List (Fin base0_0248.n × Fin base0_0248.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (10 : Fin 14))]

theorem base0_0248_unknowns : base0_0248.unknownList = base0_0248_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0248_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 6), (.pos (.cap 2), 2), (.pos (.cap 3), 4),
    (.pos (.cap 6), 2), (.pos (.paircap 5 6), 4), (.pos (.paircap 5 12), 4),
    (.pos (.paircap 6 11), 2), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 6), (.pos (.floor {4, 5} [0, 5, 6, 13]), 2),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 2), (.pos (.impossibleFloor {0, 1, 3} [0, 1, 2, 4, 7, 8, 9]), 6), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9, 10]), 2),
    (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 12]), 2), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 11, 12, 13]), 4), (.pos (.contact 0 1), 4),
    (.pos (.contact 0 2), 2), (.pos (.nosilent 0 7 1 2), 4), (.pos (.nosilent 0 8 1 4), 2),
    (.pos (.pair 1 6 (none : Option (Fin 14))), 1), (.pos (.pair 2 6 (none : Option (Fin 14))), 1), (.pos (.sees 0 3 [4, 8, 9, 10]), 4),
    (.pos (.sees 2 4 [5, 11, 13]), 2), (.pos (.sees 3 0 [1, 7, 8]), 2), (.pos (.sees 3 3 [4, 8, 9, 10]), 2),
    (.pos (.sees 6 0 [1, 7, 8]), 1), (.pos (.sees 6 1 [2, 7, 9]), 1), (.pos (.sees 6 3 [4, 8, 9, 10]), 1),
    (.pos (.sees 8 1 [2, 7, 9]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0248_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [8289], [143], [], [1565], [4173], [14441], [], [], [], [], [], [], [1808], [10272], [386], [1808], [386], [644], [1808], [644]]

/-- The masks are those of the entries. -/
theorem base0_0248_leafM_ok : base0_0248_leafM = base0_0248_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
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

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0248_chunk4 : Leaf.unkPartM base0_0248_leaf base0_0248_leafM (List.take 32 (List.drop 128 base0_0248_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0248_rest : Leaf.restPart base0_0248 base0_0248_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0248_checked : Leaf.check base0_0248 [] base0_0248_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0248) (ok := base0_0248_leaf) (chunks := [(List.take 32 base0_0248_U), (List.take 32 (List.drop 32 base0_0248_U)), (List.take 32 (List.drop 64 base0_0248_U)), (List.take 32 (List.drop 96 base0_0248_U)), (List.take 32 (List.drop 128 base0_0248_U))]) base0_0248_ok rfl ?_ base0_0248_leafM_ok ?_ base0_0248_rest
  · rw [base0_0248_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0248_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0248_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0248_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0248_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0248_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 249. A private group may be empty. -/
def base0_0249 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {1, 3}, {2, 4}, {2, 5}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 2, 2, 2, 1, 1, 2, 2, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0249_nz : NeZero base0_0249.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0249_U : List (Fin base0_0249.n × Fin base0_0249.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base0_0249_unknowns : base0_0249.unknownList = base0_0249_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0249_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 2), 1), (.pos (.cap 3), 2),
    (.pos (.cap 5), 2), (.pos (.cap 6), 1), (.pos (.paircap 6 10), 1),
    (.pos (.paircap 7 12), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 4), (.pos (.floor {1, 3} [0, 2, 4, 9]), 1),
    (.pos (.floor {2, 4} [0, 3, 5, 10]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.impossibleFloor {0, 1, 3} [0, 1, 2, 4, 7, 8, 9]), 4),
    (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 10]), 1), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 11]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 13]), 1),
    (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 10, 11, 13]), 2), (.pos (.contact 0 1), 3), (.pos (.contact 0 5), 1),
    (.pos (.nosilent 0 7 1 2), 3), (.pos (.pair 1 3 (none : Option (Fin 14))), 1), (.pos (.nosilent 0 8 1 4), 1),
    (.pos (.pair 1 5 (none : Option (Fin 14))), 1), (.pos (.pair 1 6 (none : Option (Fin 14))), 1), (.pos (.sees 0 3 [4, 8, 9, 12]), 3),
    (.pos (.sees 0 5 [6, 11, 12, 13]), 1), (.pos (.sees 3 3 [4, 8, 9, 12]), 2), (.pos (.sees 5 0 [1, 7, 8]), 1),
    (.pos (.sees 5 1 [2, 7, 9]), 1), (.pos (.sees 5 3 [4, 8, 9, 12]), 1), (.pos (.sees 6 3 [4, 8, 9, 12]), 1),
    (.pos (.sees 8 1 [2, 7, 9]), 1), (.pos (.sees 12 1 [2, 7, 9]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0249_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [533], [1065], [143], [], [1069], [2125], [8293], [11369], [], [], [], [], [], [], [], [4880], [14400], [4880], [386], [644], [4880], [4880], [644], [644]]

/-- The masks are those of the entries. -/
theorem base0_0249_leafM_ok : base0_0249_leafM = base0_0249_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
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
representative 250. A private group may be empty. -/
def base0_0250 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {1, 3}, {1, 4}, {2, 3}, {2, 5}, {4, 5}],
   [8, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 2, 1, 3], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0250_nz : NeZero base0_0250.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0250_U : List (Fin base0_0250.n × Fin base0_0250.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((11 : Fin 14), (13 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (11 : Fin 14))]

theorem base0_0250_unknowns : base0_0250.unknownList = base0_0250_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0250_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 3), 1), (.pos (.cap 4), 1), (.pos (.cap 5), 1),
    (.pos (.paircap 5 6), 3), (.pos (.paircap 6 10), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 4),
    (.pos (.floor {4, 5} [0, 5, 6, 13]), 2), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 8, 9]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 8, 11]), 1),
    (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9, 11]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 10, 13]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12, 13]), 1),
    (.pos (.floor {0, 1, 2, 4} [0, 1, 2, 3, 5, 7, 10]), 1), (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 2), 2), (.pos (.pair 1 5 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 3 [4, 8, 9, 11]), 2), (.pos (.sees 1 5 [6, 12, 13]), 1), (.pos (.sees 4 5 [6, 12, 13]), 1),
    (.pos (.sees 5 3 [4, 8, 9, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0250_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [8289], [919], [2331], [2589], [9317], [12393], [1199], [], [], [], [], [], [2832], [12352], [12352], [2832]]

/-- The masks are those of the entries. -/
theorem base0_0250_leafM_ok : base0_0250_leafM = base0_0250_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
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

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0250_chunk4 : Leaf.unkPartM base0_0250_leaf base0_0250_leafM (List.take 32 (List.drop 128 base0_0250_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0250_rest : Leaf.restPart base0_0250 base0_0250_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0250_checked : Leaf.check base0_0250 [] base0_0250_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0250) (ok := base0_0250_leaf) (chunks := [(List.take 32 base0_0250_U), (List.take 32 (List.drop 32 base0_0250_U)), (List.take 32 (List.drop 64 base0_0250_U)), (List.take 32 (List.drop 96 base0_0250_U)), (List.take 32 (List.drop 128 base0_0250_U))]) base0_0250_ok rfl ?_ base0_0250_leafM_ok ?_ base0_0250_rest
  · rw [base0_0250_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0250_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0250_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0250_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0250_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0250_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 251. A private group may be empty. -/
def base0_0251 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {2, 5}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0251_nz : NeZero base0_0251.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0251_U : List (Fin base0_0251.n × Fin base0_0251.n) :=
  [((0 : Fin 16), (0 : Fin 16)), ((0 : Fin 16), (1 : Fin 16)), ((0 : Fin 16), (2 : Fin 16)), ((0 : Fin 16), (3 : Fin 16)), ((0 : Fin 16), (4 : Fin 16)), ((0 : Fin 16), (5 : Fin 16)), ((0 : Fin 16), (6 : Fin 16)), ((0 : Fin 16), (7 : Fin 16)), ((0 : Fin 16), (8 : Fin 16)), ((0 : Fin 16), (9 : Fin 16)), ((0 : Fin 16), (10 : Fin 16)), ((0 : Fin 16), (11 : Fin 16)), ((0 : Fin 16), (12 : Fin 16)), ((0 : Fin 16), (13 : Fin 16)), ((0 : Fin 16), (14 : Fin 16)), ((0 : Fin 16), (15 : Fin 16)), ((1 : Fin 16), (0 : Fin 16)), ((1 : Fin 16), (2 : Fin 16)), ((1 : Fin 16), (3 : Fin 16)), ((1 : Fin 16), (4 : Fin 16)), ((1 : Fin 16), (5 : Fin 16)), ((1 : Fin 16), (6 : Fin 16)), ((1 : Fin 16), (9 : Fin 16)), ((1 : Fin 16), (10 : Fin 16)), ((1 : Fin 16), (11 : Fin 16)), ((1 : Fin 16), (12 : Fin 16)), ((1 : Fin 16), (13 : Fin 16)), ((1 : Fin 16), (14 : Fin 16)), ((1 : Fin 16), (15 : Fin 16)), ((2 : Fin 16), (0 : Fin 16)), ((2 : Fin 16), (1 : Fin 16)), ((2 : Fin 16), (3 : Fin 16)), ((2 : Fin 16), (4 : Fin 16)), ((2 : Fin 16), (5 : Fin 16)), ((2 : Fin 16), (6 : Fin 16)), ((2 : Fin 16), (8 : Fin 16)), ((2 : Fin 16), (11 : Fin 16)), ((2 : Fin 16), (12 : Fin 16)), ((2 : Fin 16), (13 : Fin 16)), ((2 : Fin 16), (14 : Fin 16)), ((2 : Fin 16), (15 : Fin 16)), ((3 : Fin 16), (0 : Fin 16)), ((3 : Fin 16), (1 : Fin 16)), ((3 : Fin 16), (2 : Fin 16)), ((3 : Fin 16), (4 : Fin 16)), ((3 : Fin 16), (5 : Fin 16)), ((3 : Fin 16), (6 : Fin 16)), ((3 : Fin 16), (7 : Fin 16)), ((3 : Fin 16), (8 : Fin 16)), ((3 : Fin 16), (9 : Fin 16)), ((3 : Fin 16), (10 : Fin 16)), ((3 : Fin 16), (14 : Fin 16)), ((3 : Fin 16), (15 : Fin 16)), ((4 : Fin 16), (0 : Fin 16)), ((4 : Fin 16), (1 : Fin 16)), ((4 : Fin 16), (2 : Fin 16)), ((4 : Fin 16), (3 : Fin 16)), ((4 : Fin 16), (5 : Fin 16)), ((4 : Fin 16), (6 : Fin 16)), ((4 : Fin 16), (7 : Fin 16)), ((4 : Fin 16), (10 : Fin 16)), ((4 : Fin 16), (12 : Fin 16)), ((4 : Fin 16), (13 : Fin 16)), ((4 : Fin 16), (15 : Fin 16)), ((5 : Fin 16), (0 : Fin 16)), ((5 : Fin 16), (1 : Fin 16)), ((5 : Fin 16), (2 : Fin 16)), ((5 : Fin 16), (3 : Fin 16)), ((5 : Fin 16), (4 : Fin 16)), ((5 : Fin 16), (6 : Fin 16)), ((5 : Fin 16), (7 : Fin 16)), ((5 : Fin 16), (8 : Fin 16)), ((5 : Fin 16), (9 : Fin 16)), ((5 : Fin 16), (11 : Fin 16)), ((5 : Fin 16), (13 : Fin 16)), ((5 : Fin 16), (14 : Fin 16)), ((6 : Fin 16), (0 : Fin 16)), ((6 : Fin 16), (1 : Fin 16)), ((6 : Fin 16), (2 : Fin 16)), ((6 : Fin 16), (3 : Fin 16)), ((6 : Fin 16), (4 : Fin 16)), ((6 : Fin 16), (5 : Fin 16)), ((6 : Fin 16), (7 : Fin 16)), ((6 : Fin 16), (8 : Fin 16)), ((6 : Fin 16), (9 : Fin 16)), ((6 : Fin 16), (10 : Fin 16)), ((6 : Fin 16), (11 : Fin 16)), ((6 : Fin 16), (12 : Fin 16)), ((7 : Fin 16), (0 : Fin 16)), ((7 : Fin 16), (3 : Fin 16)), ((7 : Fin 16), (4 : Fin 16)), ((7 : Fin 16), (5 : Fin 16)), ((7 : Fin 16), (6 : Fin 16)), ((7 : Fin 16), (11 : Fin 16)), ((7 : Fin 16), (12 : Fin 16)), ((7 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (14 : Fin 16)), ((7 : Fin 16), (15 : Fin 16)), ((8 : Fin 16), (0 : Fin 16)), ((8 : Fin 16), (2 : Fin 16)), ((8 : Fin 16), (3 : Fin 16)), ((8 : Fin 16), (5 : Fin 16)), ((8 : Fin 16), (6 : Fin 16)), ((8 : Fin 16), (10 : Fin 16)), ((8 : Fin 16), (12 : Fin 16)), ((8 : Fin 16), (13 : Fin 16)), ((8 : Fin 16), (15 : Fin 16)), ((9 : Fin 16), (0 : Fin 16)), ((9 : Fin 16), (1 : Fin 16)), ((9 : Fin 16), (3 : Fin 16)), ((9 : Fin 16), (5 : Fin 16)), ((9 : Fin 16), (6 : Fin 16)), ((9 : Fin 16), (12 : Fin 16)), ((9 : Fin 16), (13 : Fin 16)), ((9 : Fin 16), (15 : Fin 16)), ((10 : Fin 16), (0 : Fin 16)), ((10 : Fin 16), (1 : Fin 16)), ((10 : Fin 16), (3 : Fin 16)), ((10 : Fin 16), (4 : Fin 16)), ((10 : Fin 16), (6 : Fin 16)), ((10 : Fin 16), (8 : Fin 16)), ((10 : Fin 16), (11 : Fin 16)), ((10 : Fin 16), (13 : Fin 16)), ((10 : Fin 16), (14 : Fin 16)), ((11 : Fin 16), (0 : Fin 16)), ((11 : Fin 16), (1 : Fin 16)), ((11 : Fin 16), (2 : Fin 16)), ((11 : Fin 16), (5 : Fin 16)), ((11 : Fin 16), (6 : Fin 16)), ((11 : Fin 16), (7 : Fin 16)), ((11 : Fin 16), (10 : Fin 16)), ((11 : Fin 16), (15 : Fin 16)), ((12 : Fin 16), (0 : Fin 16)), ((12 : Fin 16), (1 : Fin 16)), ((12 : Fin 16), (2 : Fin 16)), ((12 : Fin 16), (4 : Fin 16)), ((12 : Fin 16), (6 : Fin 16)), ((12 : Fin 16), (7 : Fin 16)), ((12 : Fin 16), (8 : Fin 16)), ((12 : Fin 16), (9 : Fin 16)), ((12 : Fin 16), (14 : Fin 16)), ((13 : Fin 16), (0 : Fin 16)), ((13 : Fin 16), (1 : Fin 16)), ((13 : Fin 16), (2 : Fin 16)), ((13 : Fin 16), (4 : Fin 16)), ((13 : Fin 16), (5 : Fin 16)), ((13 : Fin 16), (7 : Fin 16)), ((13 : Fin 16), (8 : Fin 16)), ((13 : Fin 16), (9 : Fin 16)), ((13 : Fin 16), (10 : Fin 16)), ((14 : Fin 16), (0 : Fin 16)), ((14 : Fin 16), (1 : Fin 16)), ((14 : Fin 16), (2 : Fin 16)), ((14 : Fin 16), (3 : Fin 16)), ((14 : Fin 16), (5 : Fin 16)), ((14 : Fin 16), (7 : Fin 16)), ((14 : Fin 16), (10 : Fin 16)), ((14 : Fin 16), (12 : Fin 16)), ((15 : Fin 16), (0 : Fin 16)), ((15 : Fin 16), (1 : Fin 16)), ((15 : Fin 16), (2 : Fin 16)), ((15 : Fin 16), (3 : Fin 16)), ((15 : Fin 16), (4 : Fin 16)), ((15 : Fin 16), (7 : Fin 16)), ((15 : Fin 16), (8 : Fin 16)), ((15 : Fin 16), (9 : Fin 16)), ((15 : Fin 16), (11 : Fin 16))]

theorem base0_0251_unknowns : base0_0251.unknownList = base0_0251_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0251_leaf : List (Row 16 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 3), 1), (.pos (.cap 4), 1), (.pos (.cap 5), 1),
    (.pos (.cap 6), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 4), (.pos (.floor {2, 4} [0, 3, 5, 12]), 1),
    (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 8, 9]), 1), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 10]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 8, 11]), 1),
    (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 14]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 10, 15]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 13, 14]), 1),
    (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12, 13, 15]), 1), (.pos (.contact 0 1), 2), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.pair 1 3 (none : Option (Fin 16))), 1), (.pos (.nosilent 0 8 1 4), 1), (.pos (.pair 1 5 (none : Option (Fin 16))), 1),
    (.pos (.sees 0 1 [2, 7, 9, 10]), 1), (.pos (.sees 0 2 [3, 11, 12, 13]), 1), (.pos (.sees 0 3 [4, 8, 9, 11, 14]), 1),
    (.pos (.sees 0 4 [5, 10, 12, 15]), 1), (.pos (.sees 0 5 [6, 13, 14, 15]), 1), (.pos (.sees 1 5 [6, 13, 14, 15]), 1),
    (.pos (.sees 2 2 [3, 11, 12, 13]), 1), (.pos (.sees 3 1 [2, 7, 9, 10]), 1), (.pos (.sees 4 4 [5, 10, 12, 15]), 1),
    (.pos (.sees 5 3 [4, 8, 9, 11, 14]), 1), (.pos (.sees 6 0 [1, 7, 8]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0251_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [4137], [919], [1191], [2331], [16981], [33893], [26713], [45161], [], [], [], [], [], [1668], [14344], [19216], [37920], [57408], [57408], [14344], [1668], [37920], [19216], [386]]

/-- The masks are those of the entries. -/
theorem base0_0251_leafM_ok : base0_0251_leafM = base0_0251_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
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

/-- The multipliers give nonpositive combined coefficients on chunk 5. -/
theorem base0_0251_chunk5 : Leaf.unkPartM base0_0251_leaf base0_0251_leafM (List.take 32 (List.drop 160 base0_0251_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0251_rest : Leaf.restPart base0_0251 base0_0251_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0251_checked : Leaf.check base0_0251 [] base0_0251_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0251) (ok := base0_0251_leaf) (chunks := [(List.take 32 base0_0251_U), (List.take 32 (List.drop 32 base0_0251_U)), (List.take 32 (List.drop 64 base0_0251_U)), (List.take 32 (List.drop 96 base0_0251_U)), (List.take 32 (List.drop 128 base0_0251_U)), (List.take 32 (List.drop 160 base0_0251_U))]) base0_0251_ok rfl ?_ base0_0251_leafM_ok ?_ base0_0251_rest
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
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0251_chunk4
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0251_chunk5

/-- The labels, the sizes of their classes and the ordered edge total of
representative 252. A private group may be empty. -/
def base0_0252 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {1, 3}, {1, 4}, {2, 3}, {2, 5}, {3, 4}, {4, 5}],
   [8, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 2, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0252_nz : NeZero base0_0252.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0252_U : List (Fin base0_0252.n × Fin base0_0252.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((11 : Fin 15), (14 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (13 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (6 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (12 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (11 : Fin 15))]

theorem base0_0252_unknowns : base0_0252.unknownList = base0_0252_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0252_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 2), 1), (.pos (.cap 4), 1),
    (.pos (.cap 6), 2), (.pos (.cap 9), 1), (.pos (.paircap 3 6), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 3), (.pos (.floor {2, 5} [0, 3, 6, 12]), 2), (.pos (.floor {4, 5} [0, 5, 6, 14]), 1),
    (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 8, 9]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 12]), 1), (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 9, 10, 13, 14]), 1),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.nosilent 0 8 1 4), 1), (.pos (.pair 1 6 (none : Option (Fin 15))), 1), (.pos (.sees 0 1 [2, 7, 9, 10]), 1),
    (.pos (.sees 0 3 [4, 8, 9, 11, 13]), 1), (.pos (.sees 0 4 [5, 10, 13, 14]), 1), (.pos (.sees 2 2 [3, 11, 12]), 1),
    (.pos (.sees 6 0 [1, 7, 8]), 1), (.pos (.sees 6 1 [2, 7, 9, 10]), 1), (.pos (.sees 6 3 [4, 8, 9, 11, 13]), 1),
    (.pos (.sees 9 2 [3, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0252_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [4169], [16481], [919], [6233], [26229], [], [], [], [], [], [1668], [11024], [25632], [6152], [386], [1668], [11024], [6152]]

/-- The masks are those of the entries. -/
theorem base0_0252_leafM_ok : base0_0252_leafM = base0_0252_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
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
representative 253. A private group may be empty. -/
def base0_0253 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {1, 3}, {1, 4}, {2, 4}, {2, 5}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 2, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0253_nz : NeZero base0_0253.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0253_U : List (Fin base0_0253.n × Fin base0_0253.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (13 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (11 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (9 : Fin 15))]

theorem base0_0253_unknowns : base0_0253.unknownList = base0_0253_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0253_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 12), (.pos (.cap 1), 3), (.pos (.cap 2), 3),
    (.pos (.cap 3), 3), (.pos (.cap 4), 3), (.pos (.cap 5), 4),
    (.pos (.cap 6), 3), (.pos (.paircap 9 12), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 12),
    (.pos (.floor {0, 3} [0, 1, 4, 8]), 1), (.pos (.floor {2, 4} [0, 3, 5, 11]), 1), (.pos (.floor {2, 5} [0, 3, 6, 12]), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 8, 9]), 3), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 10]), 2),
    (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 8, 13]), 2), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9]), 1), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 10, 11]), 3),
    (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 13]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 10, 14]), 2), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 12, 13]), 1),
    (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 11, 12, 14]), 3), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 13, 14]), 1), (.pos (.floor {1, 2, 3, 5} [0, 2, 3, 4, 6, 9, 12, 13]), 1),
    (.pos (.contact 0 1), 6), (.pos (.contact 0 3), 2), (.pos (.contact 0 6), 1),
    (.pos (.nosilent 0 7 1 2), 5), (.pos (.pair 1 3 (none : Option (Fin 15))), 1), (.pos (.nosilent 0 8 1 4), 2),
    (.pos (.pair 1 5 (none : Option (Fin 15))), 2), (.pos (.pair 1 6 (none : Option (Fin 15))), 2), (.pos (.pair 3 4 (none : Option (Fin 15))), 1),
    (.pos (.sees 0 1 [2, 7, 9, 10]), 1), (.pos (.sees 0 2 [3, 11, 12]), 1), (.pos (.sees 0 3 [4, 8, 9, 13]), 4),
    (.pos (.sees 0 4 [5, 10, 11, 14]), 4), (.pos (.sees 0 5 [6, 12, 13, 14]), 2), (.pos (.sees 1 2 [3, 11, 12]), 2),
    (.pos (.sees 1 4 [5, 10, 11, 14]), 1), (.pos (.sees 1 5 [6, 12, 13, 14]), 1), (.pos (.sees 2 5 [6, 12, 13, 14]), 1),
    (.pos (.sees 3 0 [1, 7, 8]), 2), (.pos (.sees 3 3 [4, 8, 9, 13]), 1), (.pos (.sees 4 2 [3, 11, 12]), 1),
    (.pos (.sees 4 4 [5, 10, 11, 14]), 2), (.pos (.sees 5 0 [1, 7, 8]), 2), (.pos (.sees 5 3 [4, 8, 9, 13]), 2),
    (.pos (.sees 5 5 [6, 12, 13, 14]), 1), (.pos (.sees 6 0 [1, 7, 8]), 1), (.pos (.sees 6 1 [2, 7, 9, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0253_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [275], [2089], [4169], [143], [919], [1191], [8531], [541], [3117], [8789], [17509], [12377], [22633], [24689], [12893], [], [], [], [], [], [], [], [], [], [1668], [6152], [8976], [19488], [28736], [6152], [19488], [28736], [28736], [386], [8976], [6152], [19488], [386], [8976], [28736], [386], [1668]]

/-- The masks are those of the entries. -/
theorem base0_0253_leafM_ok : base0_0253_leafM = base0_0253_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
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

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0253_rest : Leaf.restPart base0_0253 base0_0253_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0253_checked : Leaf.check base0_0253 [] base0_0253_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0253) (ok := base0_0253_leaf) (chunks := [(List.take 32 base0_0253_U), (List.take 32 (List.drop 32 base0_0253_U)), (List.take 32 (List.drop 64 base0_0253_U)), (List.take 32 (List.drop 96 base0_0253_U)), (List.take 32 (List.drop 128 base0_0253_U))]) base0_0253_ok rfl ?_ base0_0253_leafM_ok ?_ base0_0253_rest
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
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0253_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 254. A private group may be empty. -/
def base0_0254 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {1, 3}, {1, 4}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 2, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0254_nz : NeZero base0_0254.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0254_U : List (Fin base0_0254.n × Fin base0_0254.n) :=
  [((0 : Fin 16), (0 : Fin 16)), ((0 : Fin 16), (1 : Fin 16)), ((0 : Fin 16), (2 : Fin 16)), ((0 : Fin 16), (3 : Fin 16)), ((0 : Fin 16), (4 : Fin 16)), ((0 : Fin 16), (5 : Fin 16)), ((0 : Fin 16), (6 : Fin 16)), ((0 : Fin 16), (7 : Fin 16)), ((0 : Fin 16), (8 : Fin 16)), ((0 : Fin 16), (9 : Fin 16)), ((0 : Fin 16), (10 : Fin 16)), ((0 : Fin 16), (11 : Fin 16)), ((0 : Fin 16), (12 : Fin 16)), ((0 : Fin 16), (13 : Fin 16)), ((0 : Fin 16), (14 : Fin 16)), ((0 : Fin 16), (15 : Fin 16)), ((1 : Fin 16), (0 : Fin 16)), ((1 : Fin 16), (2 : Fin 16)), ((1 : Fin 16), (3 : Fin 16)), ((1 : Fin 16), (4 : Fin 16)), ((1 : Fin 16), (5 : Fin 16)), ((1 : Fin 16), (6 : Fin 16)), ((1 : Fin 16), (9 : Fin 16)), ((1 : Fin 16), (10 : Fin 16)), ((1 : Fin 16), (11 : Fin 16)), ((1 : Fin 16), (12 : Fin 16)), ((1 : Fin 16), (13 : Fin 16)), ((1 : Fin 16), (14 : Fin 16)), ((1 : Fin 16), (15 : Fin 16)), ((2 : Fin 16), (0 : Fin 16)), ((2 : Fin 16), (1 : Fin 16)), ((2 : Fin 16), (3 : Fin 16)), ((2 : Fin 16), (4 : Fin 16)), ((2 : Fin 16), (5 : Fin 16)), ((2 : Fin 16), (6 : Fin 16)), ((2 : Fin 16), (8 : Fin 16)), ((2 : Fin 16), (11 : Fin 16)), ((2 : Fin 16), (12 : Fin 16)), ((2 : Fin 16), (13 : Fin 16)), ((2 : Fin 16), (14 : Fin 16)), ((2 : Fin 16), (15 : Fin 16)), ((3 : Fin 16), (0 : Fin 16)), ((3 : Fin 16), (1 : Fin 16)), ((3 : Fin 16), (2 : Fin 16)), ((3 : Fin 16), (4 : Fin 16)), ((3 : Fin 16), (5 : Fin 16)), ((3 : Fin 16), (6 : Fin 16)), ((3 : Fin 16), (7 : Fin 16)), ((3 : Fin 16), (8 : Fin 16)), ((3 : Fin 16), (9 : Fin 16)), ((3 : Fin 16), (10 : Fin 16)), ((3 : Fin 16), (13 : Fin 16)), ((3 : Fin 16), (14 : Fin 16)), ((3 : Fin 16), (15 : Fin 16)), ((4 : Fin 16), (0 : Fin 16)), ((4 : Fin 16), (1 : Fin 16)), ((4 : Fin 16), (2 : Fin 16)), ((4 : Fin 16), (3 : Fin 16)), ((4 : Fin 16), (5 : Fin 16)), ((4 : Fin 16), (6 : Fin 16)), ((4 : Fin 16), (7 : Fin 16)), ((4 : Fin 16), (10 : Fin 16)), ((4 : Fin 16), (11 : Fin 16)), ((4 : Fin 16), (12 : Fin 16)), ((4 : Fin 16), (15 : Fin 16)), ((5 : Fin 16), (0 : Fin 16)), ((5 : Fin 16), (1 : Fin 16)), ((5 : Fin 16), (2 : Fin 16)), ((5 : Fin 16), (3 : Fin 16)), ((5 : Fin 16), (4 : Fin 16)), ((5 : Fin 16), (6 : Fin 16)), ((5 : Fin 16), (7 : Fin 16)), ((5 : Fin 16), (8 : Fin 16)), ((5 : Fin 16), (9 : Fin 16)), ((5 : Fin 16), (12 : Fin 16)), ((5 : Fin 16), (14 : Fin 16)), ((6 : Fin 16), (0 : Fin 16)), ((6 : Fin 16), (1 : Fin 16)), ((6 : Fin 16), (2 : Fin 16)), ((6 : Fin 16), (3 : Fin 16)), ((6 : Fin 16), (4 : Fin 16)), ((6 : Fin 16), (5 : Fin 16)), ((6 : Fin 16), (7 : Fin 16)), ((6 : Fin 16), (8 : Fin 16)), ((6 : Fin 16), (9 : Fin 16)), ((6 : Fin 16), (10 : Fin 16)), ((6 : Fin 16), (11 : Fin 16)), ((6 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (0 : Fin 16)), ((7 : Fin 16), (3 : Fin 16)), ((7 : Fin 16), (4 : Fin 16)), ((7 : Fin 16), (5 : Fin 16)), ((7 : Fin 16), (6 : Fin 16)), ((7 : Fin 16), (11 : Fin 16)), ((7 : Fin 16), (12 : Fin 16)), ((7 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (14 : Fin 16)), ((7 : Fin 16), (15 : Fin 16)), ((8 : Fin 16), (0 : Fin 16)), ((8 : Fin 16), (2 : Fin 16)), ((8 : Fin 16), (3 : Fin 16)), ((8 : Fin 16), (5 : Fin 16)), ((8 : Fin 16), (6 : Fin 16)), ((8 : Fin 16), (10 : Fin 16)), ((8 : Fin 16), (11 : Fin 16)), ((8 : Fin 16), (12 : Fin 16)), ((8 : Fin 16), (15 : Fin 16)), ((9 : Fin 16), (0 : Fin 16)), ((9 : Fin 16), (1 : Fin 16)), ((9 : Fin 16), (3 : Fin 16)), ((9 : Fin 16), (5 : Fin 16)), ((9 : Fin 16), (6 : Fin 16)), ((9 : Fin 16), (11 : Fin 16)), ((9 : Fin 16), (12 : Fin 16)), ((9 : Fin 16), (15 : Fin 16)), ((10 : Fin 16), (0 : Fin 16)), ((10 : Fin 16), (1 : Fin 16)), ((10 : Fin 16), (3 : Fin 16)), ((10 : Fin 16), (4 : Fin 16)), ((10 : Fin 16), (6 : Fin 16)), ((10 : Fin 16), (8 : Fin 16)), ((10 : Fin 16), (12 : Fin 16)), ((10 : Fin 16), (14 : Fin 16)), ((11 : Fin 16), (0 : Fin 16)), ((11 : Fin 16), (1 : Fin 16)), ((11 : Fin 16), (2 : Fin 16)), ((11 : Fin 16), (4 : Fin 16)), ((11 : Fin 16), (6 : Fin 16)), ((11 : Fin 16), (7 : Fin 16)), ((11 : Fin 16), (8 : Fin 16)), ((11 : Fin 16), (9 : Fin 16)), ((11 : Fin 16), (14 : Fin 16)), ((12 : Fin 16), (0 : Fin 16)), ((12 : Fin 16), (1 : Fin 16)), ((12 : Fin 16), (2 : Fin 16)), ((12 : Fin 16), (4 : Fin 16)), ((12 : Fin 16), (5 : Fin 16)), ((12 : Fin 16), (7 : Fin 16)), ((12 : Fin 16), (8 : Fin 16)), ((12 : Fin 16), (9 : Fin 16)), ((12 : Fin 16), (10 : Fin 16)), ((12 : Fin 16), (13 : Fin 16)), ((13 : Fin 16), (0 : Fin 16)), ((13 : Fin 16), (1 : Fin 16)), ((13 : Fin 16), (2 : Fin 16)), ((13 : Fin 16), (3 : Fin 16)), ((13 : Fin 16), (6 : Fin 16)), ((13 : Fin 16), (7 : Fin 16)), ((13 : Fin 16), (12 : Fin 16)), ((14 : Fin 16), (0 : Fin 16)), ((14 : Fin 16), (1 : Fin 16)), ((14 : Fin 16), (2 : Fin 16)), ((14 : Fin 16), (3 : Fin 16)), ((14 : Fin 16), (5 : Fin 16)), ((14 : Fin 16), (7 : Fin 16)), ((14 : Fin 16), (10 : Fin 16)), ((14 : Fin 16), (11 : Fin 16)), ((15 : Fin 16), (0 : Fin 16)), ((15 : Fin 16), (1 : Fin 16)), ((15 : Fin 16), (2 : Fin 16)), ((15 : Fin 16), (3 : Fin 16)), ((15 : Fin 16), (4 : Fin 16)), ((15 : Fin 16), (7 : Fin 16)), ((15 : Fin 16), (8 : Fin 16)), ((15 : Fin 16), (9 : Fin 16))]

theorem base0_0254_unknowns : base0_0254.unknownList = base0_0254_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0254_leaf : List (Row 16 × ℤ) :=
  [
    (.pos (.cap 0), 10), (.pos (.cap 2), 5), (.pos (.cap 3), 4),
    (.pos (.cap 4), 2), (.pos (.cap 5), 3), (.pos (.cap 6), 3),
    (.pos (.cap 9), 2), (.pos (.cap 10), 1), (.pos (.paircap 3 6), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 10), (.pos (.floor {2, 5} [0, 3, 6, 12]), 3), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 2),
    (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 8, 9]), 2), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 10]), 1), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 10, 11]), 2),
    (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 10, 15]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 11, 12, 15]), 2), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 13, 14, 15]), 1),
    (.pos (.floor {1, 2, 3, 4} [0, 2, 3, 4, 5, 9, 10, 11, 13]), 2), (.pos (.floor {1, 2, 3, 5} [0, 2, 3, 4, 6, 9, 12, 14]), 2), (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 10, 11, 12, 15]), 1),
    (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 9, 10, 13, 14, 15]), 1), (.pos (.contact 0 1), 5), (.pos (.nosilent 0 7 1 2), 4),
    (.pos (.nosilent 0 8 1 4), 4), (.pos (.pair 1 6 (none : Option (Fin 16))), 1), (.pos (.sees 0 1 [2, 7, 9, 10]), 1),
    (.pos (.sees 0 3 [4, 8, 9, 13, 14]), 4), (.pos (.sees 0 4 [5, 10, 11, 13, 15]), 2), (.pos (.sees 0 5 [6, 12, 14, 15]), 2),
    (.pos (.sees 2 5 [6, 12, 14, 15]), 2), (.pos (.sees 3 0 [1, 7, 8]), 2), (.pos (.sees 3 3 [4, 8, 9, 13, 14]), 2),
    (.pos (.sees 5 0 [1, 7, 8]), 2), (.pos (.sees 5 3 [4, 8, 9, 13, 14]), 1), (.pos (.sees 6 0 [1, 7, 8]), 2),
    (.pos (.sees 6 1 [2, 7, 9, 10]), 1), (.pos (.sees 6 3 [4, 8, 9, 13, 14]), 1), (.pos (.sees 8 1 [2, 7, 9, 10]), 1),
    (.pos (.sees 15 2 [3, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0254_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [4169], [143], [919], [1191], [3117], [33893], [39017], [57457], [11837], [21085], [40045], [58997], [], [], [], [], [1668], [25360], [44064], [53312], [53312], [386], [25360], [386], [25360], [386], [1668], [25360], [1668], [6152]]

/-- The masks are those of the entries. -/
theorem base0_0254_leafM_ok : base0_0254_leafM = base0_0254_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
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

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0254_chunk4 : Leaf.unkPartM base0_0254_leaf base0_0254_leafM (List.take 32 (List.drop 128 base0_0254_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 5. -/
theorem base0_0254_chunk5 : Leaf.unkPartM base0_0254_leaf base0_0254_leafM (List.take 32 (List.drop 160 base0_0254_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0254_rest : Leaf.restPart base0_0254 base0_0254_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0254_checked : Leaf.check base0_0254 [] base0_0254_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0254) (ok := base0_0254_leaf) (chunks := [(List.take 32 base0_0254_U), (List.take 32 (List.drop 32 base0_0254_U)), (List.take 32 (List.drop 64 base0_0254_U)), (List.take 32 (List.drop 96 base0_0254_U)), (List.take 32 (List.drop 128 base0_0254_U)), (List.take 32 (List.drop 160 base0_0254_U))]) base0_0254_ok rfl ?_ base0_0254_leafM_ok ?_ base0_0254_rest
  · rw [base0_0254_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0254_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0254_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0254_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0254_chunk3
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0254_chunk4
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0254_chunk5

/-- The labels, the sizes of their classes and the ordered edge total of
representative 255. A private group may be empty. -/
def base0_0255 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {1, 3}, {1, 4}, {2, 5}, {3, 4}, {4, 5}],
   [8, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 3, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0255_nz : NeZero base0_0255.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0255_U : List (Fin base0_0255.n × Fin base0_0255.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base0_0255_unknowns : base0_0255.unknownList = base0_0255_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0255_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 19), (.pos (.cap 1), 5), (.pos (.cap 2), 5),
    (.pos (.cap 4), 5), (.pos (.cap 5), 5), (.pos (.cap 6), 6),
    (.pos (.paircap 3 6), 9), (.pos (.paircap 3 13), 5), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 19),
    (.pos (.floor {0, 3} [0, 1, 4, 8]), 3), (.pos (.impossibleFloor {2, 5} [0, 3, 6, 11]), 19), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 8, 9]), 5),
    (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 10]), 2), (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 11]), 5), (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 8, 12]), 2),
    (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 11]), 5), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 10, 12]), 5), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 10, 13]), 3),
    (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 11, 13]), 5), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 12, 13]), 3), (.pos (.contact 0 1), 7),
    (.pos (.contact 0 3), 4), (.pos (.contact 0 4), 1), (.pos (.pair 1 2 (some 7 : Option (Fin 14))), 3),
    (.pos (.nosilent 0 7 1 2), 8), (.pos (.nosilent 0 8 1 4), 4), (.pos (.pair 1 6 (none : Option (Fin 14))), 3),
    (.pos (.sees 0 1 [2, 7, 9, 10]), 4), (.pos (.sees 0 3 [4, 8, 9, 12]), 5), (.pos (.sees 0 4 [5, 10, 12, 13]), 4),
    (.pos (.sees 0 5 [6, 11, 13]), 4), (.pos (.sees 1 4 [5, 10, 12, 13]), 3), (.pos (.sees 4 2 [3, 11]), 3),
    (.pos (.sees 4 5 [6, 11, 13]), 2), (.pos (.sees 5 0 [1, 7, 8]), 3), (.pos (.sees 6 0 [1, 7, 8]), 3),
    (.pos (.sees 6 1 [2, 7, 9, 10]), 3), (.pos (.sees 6 3 [4, 8, 9, 12]), 3)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0255_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [275], [], [919], [1191], [2123], [4403], [2125], [5685], [9317], [10345], [12401], [], [], [], [], [], [], [], [1668], [4880], [13344], [10304], [13344], [2056], [10304], [386], [386], [1668], [4880]]

/-- The masks are those of the entries. -/
theorem base0_0255_leafM_ok : base0_0255_leafM = base0_0255_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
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
representative 256. A private group may be empty. -/
def base0_0256 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {1, 3}, {2, 3}, {2, 5}, {4, 5}],
   [8, 4, 4, 3, 2, 2, 1, 1, 1, 1, 2, 1, 4], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0256_nz : NeZero base0_0256.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0256_U : List (Fin base0_0256.n × Fin base0_0256.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (12 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (10 : Fin 13))]

theorem base0_0256_unknowns : base0_0256.unknownList = base0_0256_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0256_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 5 6), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.floor {4, 5} [0, 5, 6, 12]), 1), (.pos (.impossibleFloor {0, 1, 3} [0, 1, 2, 4, 7, 8, 9]), 1),
    (.pos (.impossibleFloor {0, 1, 2, 3} [0, 1, 2, 3, 4, 7, 8, 9, 10]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.sees 0 3 [4, 8, 9, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0256_leafM : List (List ℕ) :=
  [[], [], [9], [], [4193], [], [], [], [], [], [1808]]

/-- The masks are those of the entries. -/
theorem base0_0256_leafM_ok : base0_0256_leafM = base0_0256_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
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

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0256_rest : Leaf.restPart base0_0256 base0_0256_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0256_checked : Leaf.check base0_0256 [] base0_0256_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0256) (ok := base0_0256_leaf) (chunks := [(List.take 32 base0_0256_U), (List.take 32 (List.drop 32 base0_0256_U)), (List.take 32 (List.drop 64 base0_0256_U)), (List.take 32 (List.drop 96 base0_0256_U))]) base0_0256_ok rfl ?_ base0_0256_leafM_ok ?_ base0_0256_rest
  · rw [base0_0256_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0256_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0256_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0256_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0256_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 257. A private group may be empty. -/
def base0_0257 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {1, 3}, {2, 3}, {4, 5}],
   [8, 4, 4, 4, 2, 1, 1, 1, 1, 1, 2, 5], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0257_nz : NeZero base0_0257.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0257_U : List (Fin base0_0257.n × Fin base0_0257.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((1 : Fin 12), (11 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (8 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((2 : Fin 12), (11 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (8 : Fin 12)), ((3 : Fin 12), (9 : Fin 12)), ((3 : Fin 12), (11 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (11 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (9 : Fin 12)), ((5 : Fin 12), (10 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (8 : Fin 12)), ((6 : Fin 12), (9 : Fin 12)), ((6 : Fin 12), (10 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (10 : Fin 12)), ((7 : Fin 12), (11 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (2 : Fin 12)), ((8 : Fin 12), (3 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (6 : Fin 12)), ((8 : Fin 12), (11 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (3 : Fin 12)), ((9 : Fin 12), (5 : Fin 12)), ((9 : Fin 12), (6 : Fin 12)), ((9 : Fin 12), (11 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (5 : Fin 12)), ((10 : Fin 12), (6 : Fin 12)), ((10 : Fin 12), (7 : Fin 12)), ((10 : Fin 12), (11 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (1 : Fin 12)), ((11 : Fin 12), (2 : Fin 12)), ((11 : Fin 12), (3 : Fin 12)), ((11 : Fin 12), (4 : Fin 12)), ((11 : Fin 12), (7 : Fin 12)), ((11 : Fin 12), (8 : Fin 12)), ((11 : Fin 12), (9 : Fin 12)), ((11 : Fin 12), (10 : Fin 12))]

theorem base0_0257_unknowns : base0_0257.unknownList = base0_0257_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0257_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 5 6), 1), (.pos (.floor {0} [0, 1]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3]), 1), (.pos (.impossibleFloor {1, 2} [0, 2, 3]), 1),
    (.pos (.impossibleFloor {2, 3} [0, 3, 4, 10]), 1), (.pos (.floor {4, 5} [0, 5, 6, 11]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 1),
    (.pos (.impossibleFloor {0, 1, 3} [0, 1, 2, 4, 7, 8, 9]), 1), (.pos (.impossibleFloor {0, 2, 3} [0, 1, 3, 4, 8, 10]), 1), (.pos (.impossibleFloor {1, 2, 3} [0, 2, 3, 4, 9, 10]), 1),
    (.pos (.impossibleFloor {0, 1, 2, 3} [0, 1, 2, 3, 4, 7, 8, 9, 10]), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.sees 0 3 [4, 8, 9, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0257_leafM : List (List ℕ) :=
  [[], [], [3], [], [], [], [], [2145], [], [], [], [], [], [], [], [], [1808]]

/-- The masks are those of the entries. -/
theorem base0_0257_leafM_ok : base0_0257_leafM = base0_0257_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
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

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0257_rest : Leaf.restPart base0_0257 base0_0257_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0257_checked : Leaf.check base0_0257 [] base0_0257_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0257) (ok := base0_0257_leaf) (chunks := [(List.take 32 base0_0257_U), (List.take 32 (List.drop 32 base0_0257_U)), (List.take 32 (List.drop 64 base0_0257_U)), (List.take 32 (List.drop 96 base0_0257_U))]) base0_0257_ok rfl ?_ base0_0257_leafM_ok ?_ base0_0257_rest
  · rw [base0_0257_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0257_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0257_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0257_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0257_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 258. A private group may be empty. -/
def base0_0258 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {1, 3}, {2, 3}, {2, 4}, {2, 5}, {3, 5}, {4, 5}],
   [8, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 3], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0258_nz : NeZero base0_0258.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0258_U : List (Fin base0_0258.n × Fin base0_0258.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (14 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (13 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (11 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (10 : Fin 15))]

theorem base0_0258_unknowns : base0_0258.unknownList = base0_0258_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0258_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 5 6), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.floor {4, 5} [0, 5, 6, 14]), 1), (.pos (.impossibleFloor {0, 1, 3} [0, 1, 2, 4, 7, 8, 9]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.sees 0 3 [4, 8, 9, 10, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0258_leafM : List (List ℕ) :=
  [[], [], [9], [], [16481], [], [], [], [], [10000]]

/-- The masks are those of the entries. -/
theorem base0_0258_leafM_ok : base0_0258_leafM = base0_0258_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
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

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0258_chunk4 : Leaf.unkPartM base0_0258_leaf base0_0258_leafM (List.take 32 (List.drop 128 base0_0258_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0258_rest : Leaf.restPart base0_0258 base0_0258_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0258_checked : Leaf.check base0_0258 [] base0_0258_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0258) (ok := base0_0258_leaf) (chunks := [(List.take 32 base0_0258_U), (List.take 32 (List.drop 32 base0_0258_U)), (List.take 32 (List.drop 64 base0_0258_U)), (List.take 32 (List.drop 96 base0_0258_U)), (List.take 32 (List.drop 128 base0_0258_U))]) base0_0258_ok rfl ?_ base0_0258_leafM_ok ?_ base0_0258_rest
  · rw [base0_0258_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0258_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0258_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0258_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0258_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0258_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 259. A private group may be empty. -/
def base0_0259 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {1, 3}, {2, 3}, {2, 4}, {3, 5}, {4, 5}],
   [8, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 4], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0259_nz : NeZero base0_0259.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0259_U : List (Fin base0_0259.n × Fin base0_0259.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (10 : Fin 14))]

theorem base0_0259_unknowns : base0_0259.unknownList = base0_0259_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0259_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 5 6), 1), (.pos (.floor (∅ : Finset (Fin 6)) [0]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3]), 1), (.pos (.impossibleFloor {1, 2} [0, 2, 3]), 1),
    (.pos (.floor {4, 5} [0, 5, 6, 13]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.impossibleFloor {0, 1, 3} [0, 1, 2, 4, 7, 8, 9]), 1),
    (.pos (.impossibleFloor {0, 1, 2, 3} [0, 1, 2, 3, 4, 7, 8, 9, 10]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.sees 0 3 [4, 8, 9, 10, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0259_leafM : List (List ℕ) :=
  [[], [], [1], [], [], [], [8289], [], [], [], [], [], [], [], [5904]]

/-- The masks are those of the entries. -/
theorem base0_0259_leafM_ok : base0_0259_leafM = base0_0259_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class but the private groups, which may be empty. -/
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
