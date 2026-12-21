import MathProofs.Erdos151.RamseyClassFast

/-! Representatives 180 to 199 of the count triple (8, 16, 36) at 131 edges.
Every representative is a configuration with one leaf whose certificate the kernel
checks in parts: the entries, the unknowns in chunks (by the values of their positions and
the bit masks of their lists), and the remaining conditions. The unknowns are listed once;
the chunks are cuts of that list. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
representative 180. A private group that is empty is not listed. -/
def base0_0180 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 2}, {1, 3}, {2, 3}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 4], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0180_nz : NeZero base0_0180.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0180_U : List (Fin base0_0180.n × Fin base0_0180.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (13 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (11 : Fin 14))]

theorem base0_0180_unknowns : base0_0180.unknownList = base0_0180_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0180_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 4), 1),
    (.pos (.paircap 5 6), 2), (.pos (.paircap 5 12), 1), (.pos (.paircap 9 12), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 8]), 2), (.pos (.floor {4, 5} [0, 5, 6, 13]), 1),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 8, 9]), 2), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 10]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 8, 11]), 1),
    (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 12, 13]), 1), (.pos (.impossibleFloor {0, 1, 2, 3} [0, 1, 2, 3, 4, 7, 8, 9, 10, 11]), 2), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.nosilent 0 8 1 3), 1), (.pos (.pair 1 5 (none : Option (Fin 14))), 1), (.pos (.nosilent 0 9 2 3), 2),
    (.pos (.nosilent 0 10 2 4), 1), (.pos (.nosilent 0 11 3 4), 1), (.pos (.sees 1 5 [6, 12, 13]), 1),
    (.pos (.sees 9 0 [1, 7, 8]), 1), (.pos (.sees 9 3 [4, 10, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0180_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [8289], [], [1175], [2331], [12401], [], [], [], [], [], [], [], [], [], [], [12352], [386], [7184]]

/-- The masks are those of the entries. -/
theorem base0_0180_leafM_ok : base0_0180_leafM = base0_0180_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0180_plainE : base0_0180.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0180_inj : Function.Injective base0_0180.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0180_ok : Leaf.okPart base0_0180 [] base0_0180_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0180_chunk0 : Leaf.unkPartM base0_0180_leaf base0_0180_leafM (List.take 32 base0_0180_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0180_chunk1 : Leaf.unkPartM base0_0180_leaf base0_0180_leafM (List.take 32 (List.drop 32 base0_0180_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0180_chunk2 : Leaf.unkPartM base0_0180_leaf base0_0180_leafM (List.take 32 (List.drop 64 base0_0180_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0180_chunk3 : Leaf.unkPartM base0_0180_leaf base0_0180_leafM (List.take 32 (List.drop 96 base0_0180_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0180_chunk4 : Leaf.unkPartM base0_0180_leaf base0_0180_leafM (List.take 32 (List.drop 128 base0_0180_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0180_rest : Leaf.restPart base0_0180 base0_0180_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0180_checked : Leaf.check base0_0180 [] base0_0180_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0180) (ok := base0_0180_leaf) (chunks := [(List.take 32 base0_0180_U), (List.take 32 (List.drop 32 base0_0180_U)), (List.take 32 (List.drop 64 base0_0180_U)), (List.take 32 (List.drop 96 base0_0180_U)), (List.take 32 (List.drop 128 base0_0180_U))]) base0_0180_ok rfl ?_ base0_0180_leafM_ok ?_ base0_0180_rest
  · rw [base0_0180_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0180_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0180_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0180_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0180_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0180_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 181. A private group that is empty is not listed. -/
def base0_0181 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 2}, {1, 3}, {2, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 2, 3], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0181_nz : NeZero base0_0181.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0181_U : List (Fin base0_0181.n × Fin base0_0181.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (10 : Fin 14))]

theorem base0_0181_unknowns : base0_0181.unknownList = base0_0181_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0181_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 3), 1), (.pos (.cap 4), 1), (.pos (.cap 5), 1),
    (.pos (.paircap 8 10), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 3), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 8]), 3),
    (.pos (.floor {1, 2} [0, 2, 3, 9]), 1), (.pos (.floor {1, 3} [0, 2, 4, 10]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 8, 9]), 3),
    (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 8, 11]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 11]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 12, 13]), 1),
    (.pos (.floor {0, 1, 2, 3} [0, 1, 2, 3, 4, 7, 8, 9, 10]), 1), (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 5), 1), (.pos (.pair 1 2 (some 7 : Option (Fin 14))), 1), (.pos (.nosilent 0 7 1 2), 2),
    (.pos (.nosilent 0 8 1 3), 1), (.pos (.pair 1 4 (none : Option (Fin 14))), 1), (.pos (.pair 1 5 (none : Option (Fin 14))), 1),
    (.pos (.nosilent 0 9 2 3), 1), (.pos (.nosilent 0 10 2 4), 1), (.pos (.sees 0 5 [6, 12, 13]), 2),
    (.pos (.sees 1 5 [6, 12, 13]), 1), (.pos (.sees 2 4 [5, 11, 13]), 1), (.pos (.sees 3 5 [6, 12, 13]), 1),
    (.pos (.sees 5 1 [2, 7, 9, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0181_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [525], [1045], [], [2347], [2105], [12401], [1951], [], [], [], [], [], [], [], [], [], [], [12352], [12352], [10272], [12352], [1668]]

/-- The masks are those of the entries. -/
theorem base0_0181_leafM_ok : base0_0181_leafM = base0_0181_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0181_plainE : base0_0181.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0181_inj : Function.Injective base0_0181.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0181_ok : Leaf.okPart base0_0181 [] base0_0181_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0181_chunk0 : Leaf.unkPartM base0_0181_leaf base0_0181_leafM (List.take 32 base0_0181_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0181_chunk1 : Leaf.unkPartM base0_0181_leaf base0_0181_leafM (List.take 32 (List.drop 32 base0_0181_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0181_chunk2 : Leaf.unkPartM base0_0181_leaf base0_0181_leafM (List.take 32 (List.drop 64 base0_0181_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0181_chunk3 : Leaf.unkPartM base0_0181_leaf base0_0181_leafM (List.take 32 (List.drop 96 base0_0181_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0181_chunk4 : Leaf.unkPartM base0_0181_leaf base0_0181_leafM (List.take 32 (List.drop 128 base0_0181_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0181_rest : Leaf.restPart base0_0181 base0_0181_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0181_checked : Leaf.check base0_0181 [] base0_0181_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0181) (ok := base0_0181_leaf) (chunks := [(List.take 32 base0_0181_U), (List.take 32 (List.drop 32 base0_0181_U)), (List.take 32 (List.drop 64 base0_0181_U)), (List.take 32 (List.drop 96 base0_0181_U)), (List.take 32 (List.drop 128 base0_0181_U))]) base0_0181_ok rfl ?_ base0_0181_leafM_ok ?_ base0_0181_rest
  · rw [base0_0181_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0181_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0181_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0181_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0181_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0181_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 182. A private group that is empty is not listed. -/
def base0_0182 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 2}, {1, 3}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 3], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0182_nz : NeZero base0_0182.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0182_U : List (Fin base0_0182.n × Fin base0_0182.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (14 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((11 : Fin 15), (12 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (6 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (11 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (10 : Fin 15))]

theorem base0_0182_unknowns : base0_0182.unknownList = base0_0182_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0182_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 4), 1), (.pos (.paircap 5 6), 1),
    (.pos (.paircap 5 13), 1), (.pos (.paircap 6 12), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1),
    (.pos (.impossibleFloor {0, 2} [0, 1, 3, 8]), 1), (.pos (.floor {1, 3} [0, 2, 4, 10]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 8, 9]), 1),
    (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 12, 13, 14]), 1), (.pos (.contact 0 1), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.pair 1 4 (none : Option (Fin 15))), 1), (.pos (.sees 0 2 [3, 8, 9, 11]), 1), (.pos (.sees 4 2 [3, 8, 9, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0182_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [1045], [], [28785], [], [], [], [2824], [2824]]

/-- The masks are those of the entries. -/
theorem base0_0182_leafM_ok : base0_0182_leafM = base0_0182_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0182_plainE : base0_0182.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0182_inj : Function.Injective base0_0182.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0182_ok : Leaf.okPart base0_0182 [] base0_0182_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0182_chunk0 : Leaf.unkPartM base0_0182_leaf base0_0182_leafM (List.take 32 base0_0182_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0182_chunk1 : Leaf.unkPartM base0_0182_leaf base0_0182_leafM (List.take 32 (List.drop 32 base0_0182_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0182_chunk2 : Leaf.unkPartM base0_0182_leaf base0_0182_leafM (List.take 32 (List.drop 64 base0_0182_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0182_chunk3 : Leaf.unkPartM base0_0182_leaf base0_0182_leafM (List.take 32 (List.drop 96 base0_0182_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0182_chunk4 : Leaf.unkPartM base0_0182_leaf base0_0182_leafM (List.take 32 (List.drop 128 base0_0182_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0182_rest : Leaf.restPart base0_0182 base0_0182_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0182_checked : Leaf.check base0_0182 [] base0_0182_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0182) (ok := base0_0182_leaf) (chunks := [(List.take 32 base0_0182_U), (List.take 32 (List.drop 32 base0_0182_U)), (List.take 32 (List.drop 64 base0_0182_U)), (List.take 32 (List.drop 96 base0_0182_U)), (List.take 32 (List.drop 128 base0_0182_U))]) base0_0182_ok rfl ?_ base0_0182_leafM_ok ?_ base0_0182_rest
  · rw [base0_0182_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0182_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0182_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0182_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0182_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0182_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 183. A private group that is empty is not listed. -/
def base0_0183 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 2}, {1, 4}, {2, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 3, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0183_nz : NeZero base0_0183.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0183_U : List (Fin base0_0183.n × Fin base0_0183.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base0_0183_unknowns : base0_0183.unknownList = base0_0183_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0183_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 4 6), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 8]), 1), (.pos (.floor {3, 5} [0, 4, 6, 12]), 1),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 8, 9]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 1 3), 1), (.pos (.nosilent 0 9 2 3), 1),
    (.pos (.sees 0 4 [5, 10, 11, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0183_leafM : List (List ℕ) :=
  [[], [], [9], [], [], [4177], [], [], [], [], [], [], [11296]]

/-- The masks are those of the entries. -/
theorem base0_0183_leafM_ok : base0_0183_leafM = base0_0183_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0183_plainE : base0_0183.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0183_inj : Function.Injective base0_0183.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0183_ok : Leaf.okPart base0_0183 [] base0_0183_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0183_chunk0 : Leaf.unkPartM base0_0183_leaf base0_0183_leafM (List.take 32 base0_0183_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0183_chunk1 : Leaf.unkPartM base0_0183_leaf base0_0183_leafM (List.take 32 (List.drop 32 base0_0183_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0183_chunk2 : Leaf.unkPartM base0_0183_leaf base0_0183_leafM (List.take 32 (List.drop 64 base0_0183_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0183_chunk3 : Leaf.unkPartM base0_0183_leaf base0_0183_leafM (List.take 32 (List.drop 96 base0_0183_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0183_chunk4 : Leaf.unkPartM base0_0183_leaf base0_0183_leafM (List.take 32 (List.drop 128 base0_0183_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0183_rest : Leaf.restPart base0_0183 base0_0183_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0183_checked : Leaf.check base0_0183 [] base0_0183_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0183) (ok := base0_0183_leaf) (chunks := [(List.take 32 base0_0183_U), (List.take 32 (List.drop 32 base0_0183_U)), (List.take 32 (List.drop 64 base0_0183_U)), (List.take 32 (List.drop 96 base0_0183_U)), (List.take 32 (List.drop 128 base0_0183_U))]) base0_0183_ok rfl ?_ base0_0183_leafM_ok ?_ base0_0183_rest
  · rw [base0_0183_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0183_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0183_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0183_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0183_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0183_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 184. A private group that is empty is not listed. -/
def base0_0184 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 2}, {1, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0184_nz : NeZero base0_0184.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0184_U : List (Fin base0_0184.n × Fin base0_0184.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((11 : Fin 15), (12 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (6 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (11 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (9 : Fin 15))]

theorem base0_0184_unknowns : base0_0184.unknownList = base0_0184_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0184_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 8), (.pos (.cap 2), 2), (.pos (.cap 3), 1),
    (.pos (.cap 4), 3), (.pos (.cap 5), 3), (.pos (.paircap 4 6), 1),
    (.pos (.paircap 6 12), 3), (.pos (.paircap 8 10), 2), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 8),
    (.pos (.impossibleFloor {0, 2} [0, 1, 3, 8]), 8), (.pos (.floor {1, 2} [0, 2, 3, 9]), 3), (.pos (.floor {1, 4} [0, 2, 5, 10]), 3),
    (.pos (.floor {3, 4} [0, 4, 5, 12]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 8, 9]), 8), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 2),
    (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 8]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 10, 12]), 2), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 13]), 1),
    (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 12, 13, 14]), 3), (.pos (.contact 0 1), 5), (.pos (.contact 0 3), 1),
    (.pos (.contact 0 4), 1), (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 6),
    (.pos (.nosilent 0 8 1 3), 4), (.pos (.pair 1 5 (none : Option (Fin 15))), 3), (.pos (.nosilent 0 9 2 3), 2),
    (.pos (.sees 0 2 [3, 8, 9, 11]), 3), (.pos (.sees 0 4 [5, 10, 12, 14]), 1), (.pos (.sees 0 5 [6, 11, 13, 14]), 4),
    (.pos (.sees 2 5 [6, 11, 13, 14]), 2), (.pos (.sees 3 4 [5, 10, 12, 14]), 1), (.pos (.sees 4 1 [2, 7, 9, 10]), 1),
    (.pos (.sees 4 2 [3, 8, 9, 11]), 2), (.pos (.sees 5 2 [3, 8, 9, 11]), 3), (.pos (.sees 8 1 [2, 7, 9, 10]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0184_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [525], [1061], [4145], [], [151], [283], [5173], [10329], [28785], [], [], [], [], [], [], [], [], [2824], [21536], [26688], [26688], [21536], [1668], [2824], [2824], [1668]]

/-- The masks are those of the entries. -/
theorem base0_0184_leafM_ok : base0_0184_leafM = base0_0184_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0184_plainE : base0_0184.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0184_inj : Function.Injective base0_0184.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0184_ok : Leaf.okPart base0_0184 [] base0_0184_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0184_chunk0 : Leaf.unkPartM base0_0184_leaf base0_0184_leafM (List.take 32 base0_0184_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0184_chunk1 : Leaf.unkPartM base0_0184_leaf base0_0184_leafM (List.take 32 (List.drop 32 base0_0184_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0184_chunk2 : Leaf.unkPartM base0_0184_leaf base0_0184_leafM (List.take 32 (List.drop 64 base0_0184_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0184_chunk3 : Leaf.unkPartM base0_0184_leaf base0_0184_leafM (List.take 32 (List.drop 96 base0_0184_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0184_chunk4 : Leaf.unkPartM base0_0184_leaf base0_0184_leafM (List.take 32 (List.drop 128 base0_0184_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0184_rest : Leaf.restPart base0_0184 base0_0184_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0184_checked : Leaf.check base0_0184 [] base0_0184_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0184) (ok := base0_0184_leaf) (chunks := [(List.take 32 base0_0184_U), (List.take 32 (List.drop 32 base0_0184_U)), (List.take 32 (List.drop 64 base0_0184_U)), (List.take 32 (List.drop 96 base0_0184_U)), (List.take 32 (List.drop 128 base0_0184_U))]) base0_0184_ok rfl ?_ base0_0184_leafM_ok ?_ base0_0184_rest
  · rw [base0_0184_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0184_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0184_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0184_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0184_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0184_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 185. A private group that is empty is not listed. -/
def base0_0185 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 2}, {1, 5}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 2, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0185_nz : NeZero base0_0185.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0185_U : List (Fin base0_0185.n × Fin base0_0185.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (12 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (6 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (11 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (9 : Fin 15))]

theorem base0_0185_unknowns : base0_0185.unknownList = base0_0185_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0185_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 4 5), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 8]), 1), (.pos (.floor {3, 4} [0, 4, 5, 12]), 1),
    (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 8, 9]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 1 3), 1), (.pos (.nosilent 0 9 2 3), 1),
    (.pos (.sees 0 5 [6, 10, 11, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0185_leafM : List (List ℕ) :=
  [[], [], [9], [], [], [4145], [], [], [], [], [], [], [27712]]

/-- The masks are those of the entries. -/
theorem base0_0185_leafM_ok : base0_0185_leafM = base0_0185_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0185_plainE : base0_0185.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0185_inj : Function.Injective base0_0185.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0185_ok : Leaf.okPart base0_0185 [] base0_0185_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0185_chunk0 : Leaf.unkPartM base0_0185_leaf base0_0185_leafM (List.take 32 base0_0185_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0185_chunk1 : Leaf.unkPartM base0_0185_leaf base0_0185_leafM (List.take 32 (List.drop 32 base0_0185_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0185_chunk2 : Leaf.unkPartM base0_0185_leaf base0_0185_leafM (List.take 32 (List.drop 64 base0_0185_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0185_chunk3 : Leaf.unkPartM base0_0185_leaf base0_0185_leafM (List.take 32 (List.drop 96 base0_0185_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0185_chunk4 : Leaf.unkPartM base0_0185_leaf base0_0185_leafM (List.take 32 (List.drop 128 base0_0185_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0185_rest : Leaf.restPart base0_0185 base0_0185_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0185_checked : Leaf.check base0_0185 [] base0_0185_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0185) (ok := base0_0185_leaf) (chunks := [(List.take 32 base0_0185_U), (List.take 32 (List.drop 32 base0_0185_U)), (List.take 32 (List.drop 64 base0_0185_U)), (List.take 32 (List.drop 96 base0_0185_U)), (List.take 32 (List.drop 128 base0_0185_U))]) base0_0185_ok rfl ?_ base0_0185_leafM_ok ?_ base0_0185_rest
  · rw [base0_0185_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0185_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0185_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0185_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0185_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0185_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 186. A private group that is empty is not listed. -/
def base0_0186 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {2, 3}, {2, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 2, 1, 1, 4], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0186_nz : NeZero base0_0186.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0186_U : List (Fin base0_0186.n × Fin base0_0186.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (12 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (10 : Fin 13))]

theorem base0_0186_unknowns : base0_0186.unknownList = base0_0186_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0186_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.paircap 5 6), 2), (.pos (.paircap 5 11), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2),
    (.pos (.impossibleFloor {0, 2} [0, 1, 3, 8]), 2), (.pos (.impossibleFloor {1, 3} [0, 2, 4, 9]), 2), (.pos (.floor {4, 5} [0, 5, 6, 12]), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 1), (.pos (.impossibleFloor {0, 1, 3} [0, 1, 2, 4, 7, 9]), 2), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9, 10]), 1),
    (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 11, 12]), 1), (.pos (.impossibleFloor {0, 1, 2, 3} [0, 1, 2, 3, 4, 7, 8, 9, 10]), 2), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 4), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.nosilent 0 8 1 3), 1), (.pos (.nosilent 0 9 2 4), 1), (.pos (.nosilent 0 10 3 4), 1),
    (.pos (.sees 2 5 [6, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0186_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [4193], [399], [], [1565], [6249], [], [], [], [], [], [], [], [], [6208]]

/-- The masks are those of the entries. -/
theorem base0_0186_leafM_ok : base0_0186_leafM = base0_0186_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0186_plainE : base0_0186.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0186_inj : Function.Injective base0_0186.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0186_ok : Leaf.okPart base0_0186 [] base0_0186_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0186_chunk0 : Leaf.unkPartM base0_0186_leaf base0_0186_leafM (List.take 32 base0_0186_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0186_chunk1 : Leaf.unkPartM base0_0186_leaf base0_0186_leafM (List.take 32 (List.drop 32 base0_0186_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0186_chunk2 : Leaf.unkPartM base0_0186_leaf base0_0186_leafM (List.take 32 (List.drop 64 base0_0186_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0186_chunk3 : Leaf.unkPartM base0_0186_leaf base0_0186_leafM (List.take 32 (List.drop 96 base0_0186_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0186_rest : Leaf.restPart base0_0186 base0_0186_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0186_checked : Leaf.check base0_0186 [] base0_0186_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0186) (ok := base0_0186_leaf) (chunks := [(List.take 32 base0_0186_U), (List.take 32 (List.drop 32 base0_0186_U)), (List.take 32 (List.drop 64 base0_0186_U)), (List.take 32 (List.drop 96 base0_0186_U))]) base0_0186_ok rfl ?_ base0_0186_leafM_ok ?_ base0_0186_rest
  · rw [base0_0186_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0186_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0186_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0186_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0186_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 187. A private group that is empty is not listed. -/
def base0_0187 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {2, 4}, {2, 5}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 2, 1, 1, 1, 3], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0187_nz : NeZero base0_0187.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0187_U : List (Fin base0_0187.n × Fin base0_0187.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base0_0187_unknowns : base0_0187.unknownList = base0_0187_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0187_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 2), 2), (.pos (.cap 3), 2),
    (.pos (.cap 6), 1), (.pos (.paircap 5 11), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 3),
    (.pos (.impossibleFloor {0, 2} [0, 1, 3, 8]), 3), (.pos (.impossibleFloor {1, 3} [0, 2, 4, 9]), 3), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 2),
    (.pos (.impossibleFloor {0, 1, 3} [0, 1, 2, 4, 7, 9]), 3), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9]), 1), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 10]), 1),
    (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 12]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 10, 11, 13]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 4), 1), (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.nosilent 0 8 1 3), 1), (.pos (.nosilent 0 9 2 4), 1), (.pos (.sees 0 5 [6, 11, 12, 13]), 2),
    (.pos (.sees 2 4 [5, 10, 13]), 1), (.pos (.sees 2 5 [6, 11, 12, 13]), 1), (.pos (.sees 3 3 [4, 9, 12]), 1),
    (.pos (.sees 3 5 [6, 11, 12, 13]), 1), (.pos (.sees 6 0 [1, 7, 8]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0187_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [399], [], [541], [1069], [4693], [11369], [], [], [], [], [], [], [14400], [9248], [14400], [4624], [14400], [386]]

/-- The masks are those of the entries. -/
theorem base0_0187_leafM_ok : base0_0187_leafM = base0_0187_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0187_plainE : base0_0187.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0187_inj : Function.Injective base0_0187.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0187_ok : Leaf.okPart base0_0187 [] base0_0187_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0187_chunk0 : Leaf.unkPartM base0_0187_leaf base0_0187_leafM (List.take 32 base0_0187_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0187_chunk1 : Leaf.unkPartM base0_0187_leaf base0_0187_leafM (List.take 32 (List.drop 32 base0_0187_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0187_chunk2 : Leaf.unkPartM base0_0187_leaf base0_0187_leafM (List.take 32 (List.drop 64 base0_0187_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0187_chunk3 : Leaf.unkPartM base0_0187_leaf base0_0187_leafM (List.take 32 (List.drop 96 base0_0187_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0187_chunk4 : Leaf.unkPartM base0_0187_leaf base0_0187_leafM (List.take 32 (List.drop 128 base0_0187_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0187_rest : Leaf.restPart base0_0187 base0_0187_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0187_checked : Leaf.check base0_0187 [] base0_0187_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0187) (ok := base0_0187_leaf) (chunks := [(List.take 32 base0_0187_U), (List.take 32 (List.drop 32 base0_0187_U)), (List.take 32 (List.drop 64 base0_0187_U)), (List.take 32 (List.drop 96 base0_0187_U)), (List.take 32 (List.drop 128 base0_0187_U))]) base0_0187_ok rfl ?_ base0_0187_leafM_ok ?_ base0_0187_rest
  · rw [base0_0187_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0187_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0187_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0187_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0187_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0187_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 188. A private group that is empty is not listed. -/
def base0_0188 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {2, 5}, {3, 4}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 2, 2, 1, 3], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0188_nz : NeZero base0_0188.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0188_U : List (Fin base0_0188.n × Fin base0_0188.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (6 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (9 : Fin 13))]

theorem base0_0188_unknowns : base0_0188.unknownList = base0_0188_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0188_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 2), 2), (.pos (.cap 3), 2),
    (.pos (.cap 4), 1), (.pos (.cap 5), 2), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 4),
    (.pos (.impossibleFloor {0, 2} [0, 1, 3, 8]), 4), (.pos (.impossibleFloor {1, 3} [0, 2, 4, 9]), 4), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 2),
    (.pos (.impossibleFloor {0, 1, 3} [0, 1, 2, 4, 7, 9]), 4), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 11]), 2),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 11]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 10, 12]), 2), (.pos (.contact 0 1), 2),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 4), 1), (.pos (.contact 0 5), 1),
    (.pos (.nosilent 0 7 1 2), 2), (.pos (.nosilent 0 8 1 3), 2), (.pos (.pair 2 3 (none : Option (Fin 13))), 1),
    (.pos (.nosilent 0 9 2 4), 1), (.pos (.pair 2 5 (none : Option (Fin 13))), 2), (.pos (.pair 3 5 (none : Option (Fin 13))), 1),
    (.pos (.sees 0 5 [6, 10, 12]), 2), (.pos (.sees 2 5 [6, 10, 12]), 2), (.pos (.sees 3 3 [4, 9, 11]), 1),
    (.pos (.sees 4 0 [1, 7, 8]), 1), (.pos (.sees 4 5 [6, 10, 12]), 1), (.pos (.sees 5 0 [1, 7, 8]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0188_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [399], [], [541], [2613], [2105], [5225], [], [], [], [], [], [], [], [], [], [], [5184], [5184], [2576], [386], [5184], [386]]

/-- The masks are those of the entries. -/
theorem base0_0188_leafM_ok : base0_0188_leafM = base0_0188_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0188_plainE : base0_0188.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0188_inj : Function.Injective base0_0188.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0188_ok : Leaf.okPart base0_0188 [] base0_0188_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0188_chunk0 : Leaf.unkPartM base0_0188_leaf base0_0188_leafM (List.take 32 base0_0188_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0188_chunk1 : Leaf.unkPartM base0_0188_leaf base0_0188_leafM (List.take 32 (List.drop 32 base0_0188_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0188_chunk2 : Leaf.unkPartM base0_0188_leaf base0_0188_leafM (List.take 32 (List.drop 64 base0_0188_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0188_chunk3 : Leaf.unkPartM base0_0188_leaf base0_0188_leafM (List.take 32 (List.drop 96 base0_0188_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0188_rest : Leaf.restPart base0_0188 base0_0188_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0188_checked : Leaf.check base0_0188 [] base0_0188_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0188) (ok := base0_0188_leaf) (chunks := [(List.take 32 base0_0188_U), (List.take 32 (List.drop 32 base0_0188_U)), (List.take 32 (List.drop 64 base0_0188_U)), (List.take 32 (List.drop 96 base0_0188_U))]) base0_0188_ok rfl ?_ base0_0188_leafM_ok ?_ base0_0188_rest
  · rw [base0_0188_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0188_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0188_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0188_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0188_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 189. A private group that is empty is not listed. -/
def base0_0189 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 5}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 3], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0189_nz : NeZero base0_0189.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0189_U : List (Fin base0_0189.n × Fin base0_0189.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((11 : Fin 15), (14 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (11 : Fin 15))]

theorem base0_0189_unknowns : base0_0189.unknownList = base0_0189_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0189_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 8]), 2), (.pos (.floor {1, 3} [0, 2, 4, 9]), 1),
    (.pos (.floor {2, 3} [0, 3, 4, 11]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 1), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 10]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.nosilent 0 8 1 3), 1), (.pos (.nosilent 0 9 2 4), 1), (.pos (.nosilent 0 11 3 4), 1),
    (.pos (.sees 0 5 [6, 12, 13, 14]), 2), (.pos (.sees 2 5 [6, 12, 13, 14]), 1), (.pos (.sees 3 5 [6, 12, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0189_leafM : List (List ℕ) :=
  [[], [], [], [], [], [533], [2073], [399], [1069], [], [], [], [], [], [], [28736], [28736], [28736]]

/-- The masks are those of the entries. -/
theorem base0_0189_leafM_ok : base0_0189_leafM = base0_0189_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0189_plainE : base0_0189.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0189_inj : Function.Injective base0_0189.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0189_ok : Leaf.okPart base0_0189 [] base0_0189_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0189_chunk0 : Leaf.unkPartM base0_0189_leaf base0_0189_leafM (List.take 32 base0_0189_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0189_chunk1 : Leaf.unkPartM base0_0189_leaf base0_0189_leafM (List.take 32 (List.drop 32 base0_0189_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0189_chunk2 : Leaf.unkPartM base0_0189_leaf base0_0189_leafM (List.take 32 (List.drop 64 base0_0189_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0189_chunk3 : Leaf.unkPartM base0_0189_leaf base0_0189_leafM (List.take 32 (List.drop 96 base0_0189_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0189_chunk4 : Leaf.unkPartM base0_0189_leaf base0_0189_leafM (List.take 32 (List.drop 128 base0_0189_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0189_rest : Leaf.restPart base0_0189 base0_0189_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0189_checked : Leaf.check base0_0189 [] base0_0189_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0189) (ok := base0_0189_leaf) (chunks := [(List.take 32 base0_0189_U), (List.take 32 (List.drop 32 base0_0189_U)), (List.take 32 (List.drop 64 base0_0189_U)), (List.take 32 (List.drop 96 base0_0189_U)), (List.take 32 (List.drop 128 base0_0189_U))]) base0_0189_ok rfl ?_ base0_0189_leafM_ok ?_ base0_0189_rest
  · rw [base0_0189_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0189_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0189_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0189_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0189_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0189_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 190. A private group that is empty is not listed. -/
def base0_0190 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {1, 4}, {2, 4}, {2, 5}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0190_nz : NeZero base0_0190.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0190_U : List (Fin base0_0190.n × Fin base0_0190.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (13 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (11 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (9 : Fin 15))]

theorem base0_0190_unknowns : base0_0190.unknownList = base0_0190_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0190_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 8]), 2), (.pos (.floor {1, 3} [0, 2, 4, 9]), 1),
    (.pos (.floor {2, 3} [0, 3, 4]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 1), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 10, 11]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.nosilent 0 8 1 3), 1), (.pos (.nosilent 0 9 2 4), 1), (.pos (.sees 0 5 [6, 12, 13, 14]), 2),
    (.pos (.sees 2 5 [6, 12, 13, 14]), 1), (.pos (.sees 3 5 [6, 12, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0190_leafM : List (List ℕ) :=
  [[], [], [], [], [], [533], [25], [399], [3117], [], [], [], [], [], [28736], [28736], [28736]]

/-- The masks are those of the entries. -/
theorem base0_0190_leafM_ok : base0_0190_leafM = base0_0190_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0190_plainE : base0_0190.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0190_inj : Function.Injective base0_0190.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0190_ok : Leaf.okPart base0_0190 [] base0_0190_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0190_chunk0 : Leaf.unkPartM base0_0190_leaf base0_0190_leafM (List.take 32 base0_0190_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0190_chunk1 : Leaf.unkPartM base0_0190_leaf base0_0190_leafM (List.take 32 (List.drop 32 base0_0190_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0190_chunk2 : Leaf.unkPartM base0_0190_leaf base0_0190_leafM (List.take 32 (List.drop 64 base0_0190_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0190_chunk3 : Leaf.unkPartM base0_0190_leaf base0_0190_leafM (List.take 32 (List.drop 96 base0_0190_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0190_chunk4 : Leaf.unkPartM base0_0190_leaf base0_0190_leafM (List.take 32 (List.drop 128 base0_0190_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0190_rest : Leaf.restPart base0_0190 base0_0190_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0190_checked : Leaf.check base0_0190 [] base0_0190_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0190) (ok := base0_0190_leaf) (chunks := [(List.take 32 base0_0190_U), (List.take 32 (List.drop 32 base0_0190_U)), (List.take 32 (List.drop 64 base0_0190_U)), (List.take 32 (List.drop 96 base0_0190_U)), (List.take 32 (List.drop 128 base0_0190_U))]) base0_0190_ok rfl ?_ base0_0190_leafM_ok ?_ base0_0190_rest
  · rw [base0_0190_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0190_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0190_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0190_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0190_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0190_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 191. A private group that is empty is not listed. -/
def base0_0191 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {1, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 2, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0191_nz : NeZero base0_0191.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0191_U : List (Fin base0_0191.n × Fin base0_0191.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((11 : Fin 15), (12 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (6 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (11 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (9 : Fin 15))]

theorem base0_0191_unknowns : base0_0191.unknownList = base0_0191_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0191_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.cap 4), 1), (.pos (.cap 5), 1), (.pos (.paircap 6 12), 1),
    (.pos (.paircap 11 12), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 3), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 8]), 3),
    (.pos (.floor {1, 3} [0, 2, 4, 9]), 1), (.pos (.floor {2, 3} [0, 3, 4]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 1),
    (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 10]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 10, 12]), 1), (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 11, 12, 13, 14]), 1),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 2),
    (.pos (.nosilent 0 8 1 3), 2), (.pos (.nosilent 0 9 2 4), 1), (.pos (.sees 0 5 [6, 11, 13, 14]), 2),
    (.pos (.sees 2 5 [6, 11, 13, 14]), 1), (.pos (.sees 4 0 [1, 7, 8]), 1), (.pos (.sees 5 0 [1, 7, 8]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0191_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [533], [25], [399], [1069], [5685], [30841], [], [], [], [], [], [26688], [26688], [386], [386]]

/-- The masks are those of the entries. -/
theorem base0_0191_leafM_ok : base0_0191_leafM = base0_0191_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0191_plainE : base0_0191.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0191_inj : Function.Injective base0_0191.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0191_ok : Leaf.okPart base0_0191 [] base0_0191_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0191_chunk0 : Leaf.unkPartM base0_0191_leaf base0_0191_leafM (List.take 32 base0_0191_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0191_chunk1 : Leaf.unkPartM base0_0191_leaf base0_0191_leafM (List.take 32 (List.drop 32 base0_0191_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0191_chunk2 : Leaf.unkPartM base0_0191_leaf base0_0191_leafM (List.take 32 (List.drop 64 base0_0191_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0191_chunk3 : Leaf.unkPartM base0_0191_leaf base0_0191_leafM (List.take 32 (List.drop 96 base0_0191_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0191_chunk4 : Leaf.unkPartM base0_0191_leaf base0_0191_leafM (List.take 32 (List.drop 128 base0_0191_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0191_rest : Leaf.restPart base0_0191 base0_0191_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0191_checked : Leaf.check base0_0191 [] base0_0191_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0191) (ok := base0_0191_leaf) (chunks := [(List.take 32 base0_0191_U), (List.take 32 (List.drop 32 base0_0191_U)), (List.take 32 (List.drop 64 base0_0191_U)), (List.take 32 (List.drop 96 base0_0191_U)), (List.take 32 (List.drop 128 base0_0191_U))]) base0_0191_ok rfl ?_ base0_0191_leafM_ok ?_ base0_0191_rest
  · rw [base0_0191_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0191_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0191_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0191_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0191_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0191_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 192. A private group that is empty is not listed. -/
def base0_0192 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {1, 5}, {2, 3}, {2, 5}, {3, 4}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 3], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0192_nz : NeZero base0_0192.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0192_U : List (Fin base0_0192.n × Fin base0_0192.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((11 : Fin 15), (14 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (13 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (6 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (12 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (11 : Fin 15))]

theorem base0_0192_unknowns : base0_0192.unknownList = base0_0192_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0192_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 4), 1),
    (.pos (.floor {2} [0, 3]), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 8]), 2),
    (.pos (.floor {3, 4} [0, 4, 5, 13]), 1), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 9]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 8, 11]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 5), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 1 3), 1), (.pos (.pair 1 5 (none : Option (Fin 15))), 1),
    (.pos (.nosilent 0 9 2 4), 1), (.pos (.nosilent 0 11 3 4), 1), (.pos (.sees 0 5 [6, 10, 12, 14]), 2),
    (.pos (.sees 1 5 [6, 10, 12, 14]), 1), (.pos (.sees 4 5 [6, 10, 12, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0192_leafM : List (List ℕ) :=
  [[], [], [], [9], [], [], [8241], [663], [2331], [], [], [], [], [], [], [], [], [21568], [21568], [21568]]

/-- The masks are those of the entries. -/
theorem base0_0192_leafM_ok : base0_0192_leafM = base0_0192_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0192_plainE : base0_0192.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0192_inj : Function.Injective base0_0192.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0192_ok : Leaf.okPart base0_0192 [] base0_0192_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0192_chunk0 : Leaf.unkPartM base0_0192_leaf base0_0192_leafM (List.take 32 base0_0192_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0192_chunk1 : Leaf.unkPartM base0_0192_leaf base0_0192_leafM (List.take 32 (List.drop 32 base0_0192_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0192_chunk2 : Leaf.unkPartM base0_0192_leaf base0_0192_leafM (List.take 32 (List.drop 64 base0_0192_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0192_chunk3 : Leaf.unkPartM base0_0192_leaf base0_0192_leafM (List.take 32 (List.drop 96 base0_0192_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0192_chunk4 : Leaf.unkPartM base0_0192_leaf base0_0192_leafM (List.take 32 (List.drop 128 base0_0192_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0192_rest : Leaf.restPart base0_0192 base0_0192_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0192_checked : Leaf.check base0_0192 [] base0_0192_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0192) (ok := base0_0192_leaf) (chunks := [(List.take 32 base0_0192_U), (List.take 32 (List.drop 32 base0_0192_U)), (List.take 32 (List.drop 64 base0_0192_U)), (List.take 32 (List.drop 96 base0_0192_U)), (List.take 32 (List.drop 128 base0_0192_U))]) base0_0192_ok rfl ?_ base0_0192_leafM_ok ?_ base0_0192_rest
  · rw [base0_0192_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0192_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0192_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0192_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0192_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0192_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 193. A private group that is empty is not listed. -/
def base0_0193 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {1, 5}, {2, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 2, 2, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0193_nz : NeZero base0_0193.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0193_U : List (Fin base0_0193.n × Fin base0_0193.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base0_0193_unknowns : base0_0193.unknownList = base0_0193_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0193_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.cap 6), 1), (.pos (.cap 10), 1), (.pos (.paircap 3 5), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 8]), 2), (.pos (.floor {2, 4} [0, 3, 5, 11]), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 10, 12]), 1), (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 10, 11, 13]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 4), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.nosilent 0 8 1 3), 1), (.pos (.nosilent 0 9 2 4), 1), (.pos (.sees 0 5 [6, 10, 12, 13]), 1),
    (.pos (.sees 3 3 [4, 9, 12]), 1), (.pos (.sees 6 0 [1, 7, 8]), 1), (.pos (.sees 10 0 [1, 7, 8]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0193_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [2089], [399], [5717], [11373], [], [], [], [], [], [13376], [4624], [386], [386]]

/-- The masks are those of the entries. -/
theorem base0_0193_leafM_ok : base0_0193_leafM = base0_0193_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0193_plainE : base0_0193.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0193_inj : Function.Injective base0_0193.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0193_ok : Leaf.okPart base0_0193 [] base0_0193_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0193_chunk0 : Leaf.unkPartM base0_0193_leaf base0_0193_leafM (List.take 32 base0_0193_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0193_chunk1 : Leaf.unkPartM base0_0193_leaf base0_0193_leafM (List.take 32 (List.drop 32 base0_0193_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0193_chunk2 : Leaf.unkPartM base0_0193_leaf base0_0193_leafM (List.take 32 (List.drop 64 base0_0193_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0193_chunk3 : Leaf.unkPartM base0_0193_leaf base0_0193_leafM (List.take 32 (List.drop 96 base0_0193_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0193_chunk4 : Leaf.unkPartM base0_0193_leaf base0_0193_leafM (List.take 32 (List.drop 128 base0_0193_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0193_rest : Leaf.restPart base0_0193 base0_0193_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0193_checked : Leaf.check base0_0193 [] base0_0193_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0193) (ok := base0_0193_leaf) (chunks := [(List.take 32 base0_0193_U), (List.take 32 (List.drop 32 base0_0193_U)), (List.take 32 (List.drop 64 base0_0193_U)), (List.take 32 (List.drop 96 base0_0193_U)), (List.take 32 (List.drop 128 base0_0193_U))]) base0_0193_ok rfl ?_ base0_0193_leafM_ok ?_ base0_0193_rest
  · rw [base0_0193_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0193_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0193_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0193_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0193_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0193_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 194. A private group that is empty is not listed. -/
def base0_0194 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {1, 5}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0194_nz : NeZero base0_0194.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0194_U : List (Fin base0_0194.n × Fin base0_0194.n) :=
  [((0 : Fin 16), (0 : Fin 16)), ((0 : Fin 16), (1 : Fin 16)), ((0 : Fin 16), (2 : Fin 16)), ((0 : Fin 16), (3 : Fin 16)), ((0 : Fin 16), (4 : Fin 16)), ((0 : Fin 16), (5 : Fin 16)), ((0 : Fin 16), (6 : Fin 16)), ((0 : Fin 16), (7 : Fin 16)), ((0 : Fin 16), (8 : Fin 16)), ((0 : Fin 16), (9 : Fin 16)), ((0 : Fin 16), (10 : Fin 16)), ((0 : Fin 16), (11 : Fin 16)), ((0 : Fin 16), (12 : Fin 16)), ((0 : Fin 16), (13 : Fin 16)), ((0 : Fin 16), (14 : Fin 16)), ((0 : Fin 16), (15 : Fin 16)), ((1 : Fin 16), (0 : Fin 16)), ((1 : Fin 16), (2 : Fin 16)), ((1 : Fin 16), (3 : Fin 16)), ((1 : Fin 16), (4 : Fin 16)), ((1 : Fin 16), (5 : Fin 16)), ((1 : Fin 16), (6 : Fin 16)), ((1 : Fin 16), (9 : Fin 16)), ((1 : Fin 16), (10 : Fin 16)), ((1 : Fin 16), (11 : Fin 16)), ((1 : Fin 16), (12 : Fin 16)), ((1 : Fin 16), (13 : Fin 16)), ((1 : Fin 16), (14 : Fin 16)), ((1 : Fin 16), (15 : Fin 16)), ((2 : Fin 16), (0 : Fin 16)), ((2 : Fin 16), (1 : Fin 16)), ((2 : Fin 16), (3 : Fin 16)), ((2 : Fin 16), (4 : Fin 16)), ((2 : Fin 16), (5 : Fin 16)), ((2 : Fin 16), (6 : Fin 16)), ((2 : Fin 16), (8 : Fin 16)), ((2 : Fin 16), (11 : Fin 16)), ((2 : Fin 16), (12 : Fin 16)), ((2 : Fin 16), (13 : Fin 16)), ((2 : Fin 16), (14 : Fin 16)), ((2 : Fin 16), (15 : Fin 16)), ((3 : Fin 16), (0 : Fin 16)), ((3 : Fin 16), (1 : Fin 16)), ((3 : Fin 16), (2 : Fin 16)), ((3 : Fin 16), (4 : Fin 16)), ((3 : Fin 16), (5 : Fin 16)), ((3 : Fin 16), (6 : Fin 16)), ((3 : Fin 16), (7 : Fin 16)), ((3 : Fin 16), (9 : Fin 16)), ((3 : Fin 16), (10 : Fin 16)), ((3 : Fin 16), (13 : Fin 16)), ((3 : Fin 16), (14 : Fin 16)), ((3 : Fin 16), (15 : Fin 16)), ((4 : Fin 16), (0 : Fin 16)), ((4 : Fin 16), (1 : Fin 16)), ((4 : Fin 16), (2 : Fin 16)), ((4 : Fin 16), (3 : Fin 16)), ((4 : Fin 16), (5 : Fin 16)), ((4 : Fin 16), (6 : Fin 16)), ((4 : Fin 16), (7 : Fin 16)), ((4 : Fin 16), (8 : Fin 16)), ((4 : Fin 16), (10 : Fin 16)), ((4 : Fin 16), (11 : Fin 16)), ((4 : Fin 16), (12 : Fin 16)), ((4 : Fin 16), (15 : Fin 16)), ((5 : Fin 16), (0 : Fin 16)), ((5 : Fin 16), (1 : Fin 16)), ((5 : Fin 16), (2 : Fin 16)), ((5 : Fin 16), (3 : Fin 16)), ((5 : Fin 16), (4 : Fin 16)), ((5 : Fin 16), (6 : Fin 16)), ((5 : Fin 16), (7 : Fin 16)), ((5 : Fin 16), (8 : Fin 16)), ((5 : Fin 16), (9 : Fin 16)), ((5 : Fin 16), (10 : Fin 16)), ((5 : Fin 16), (12 : Fin 16)), ((5 : Fin 16), (14 : Fin 16)), ((6 : Fin 16), (0 : Fin 16)), ((6 : Fin 16), (1 : Fin 16)), ((6 : Fin 16), (2 : Fin 16)), ((6 : Fin 16), (3 : Fin 16)), ((6 : Fin 16), (4 : Fin 16)), ((6 : Fin 16), (5 : Fin 16)), ((6 : Fin 16), (7 : Fin 16)), ((6 : Fin 16), (8 : Fin 16)), ((6 : Fin 16), (9 : Fin 16)), ((6 : Fin 16), (11 : Fin 16)), ((6 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (0 : Fin 16)), ((7 : Fin 16), (3 : Fin 16)), ((7 : Fin 16), (4 : Fin 16)), ((7 : Fin 16), (5 : Fin 16)), ((7 : Fin 16), (6 : Fin 16)), ((7 : Fin 16), (11 : Fin 16)), ((7 : Fin 16), (12 : Fin 16)), ((7 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (14 : Fin 16)), ((7 : Fin 16), (15 : Fin 16)), ((8 : Fin 16), (0 : Fin 16)), ((8 : Fin 16), (2 : Fin 16)), ((8 : Fin 16), (4 : Fin 16)), ((8 : Fin 16), (5 : Fin 16)), ((8 : Fin 16), (6 : Fin 16)), ((8 : Fin 16), (9 : Fin 16)), ((8 : Fin 16), (10 : Fin 16)), ((8 : Fin 16), (13 : Fin 16)), ((8 : Fin 16), (14 : Fin 16)), ((8 : Fin 16), (15 : Fin 16)), ((9 : Fin 16), (0 : Fin 16)), ((9 : Fin 16), (1 : Fin 16)), ((9 : Fin 16), (3 : Fin 16)), ((9 : Fin 16), (5 : Fin 16)), ((9 : Fin 16), (6 : Fin 16)), ((9 : Fin 16), (8 : Fin 16)), ((9 : Fin 16), (11 : Fin 16)), ((9 : Fin 16), (12 : Fin 16)), ((9 : Fin 16), (15 : Fin 16)), ((10 : Fin 16), (0 : Fin 16)), ((10 : Fin 16), (1 : Fin 16)), ((10 : Fin 16), (3 : Fin 16)), ((10 : Fin 16), (4 : Fin 16)), ((10 : Fin 16), (5 : Fin 16)), ((10 : Fin 16), (8 : Fin 16)), ((10 : Fin 16), (11 : Fin 16)), ((10 : Fin 16), (13 : Fin 16)), ((11 : Fin 16), (0 : Fin 16)), ((11 : Fin 16), (1 : Fin 16)), ((11 : Fin 16), (2 : Fin 16)), ((11 : Fin 16), (4 : Fin 16)), ((11 : Fin 16), (6 : Fin 16)), ((11 : Fin 16), (7 : Fin 16)), ((11 : Fin 16), (9 : Fin 16)), ((11 : Fin 16), (10 : Fin 16)), ((11 : Fin 16), (14 : Fin 16)), ((12 : Fin 16), (0 : Fin 16)), ((12 : Fin 16), (1 : Fin 16)), ((12 : Fin 16), (2 : Fin 16)), ((12 : Fin 16), (4 : Fin 16)), ((12 : Fin 16), (5 : Fin 16)), ((12 : Fin 16), (7 : Fin 16)), ((12 : Fin 16), (9 : Fin 16)), ((12 : Fin 16), (13 : Fin 16)), ((13 : Fin 16), (0 : Fin 16)), ((13 : Fin 16), (1 : Fin 16)), ((13 : Fin 16), (2 : Fin 16)), ((13 : Fin 16), (3 : Fin 16)), ((13 : Fin 16), (6 : Fin 16)), ((13 : Fin 16), (7 : Fin 16)), ((13 : Fin 16), (8 : Fin 16)), ((13 : Fin 16), (10 : Fin 16)), ((13 : Fin 16), (12 : Fin 16)), ((14 : Fin 16), (0 : Fin 16)), ((14 : Fin 16), (1 : Fin 16)), ((14 : Fin 16), (2 : Fin 16)), ((14 : Fin 16), (3 : Fin 16)), ((14 : Fin 16), (5 : Fin 16)), ((14 : Fin 16), (7 : Fin 16)), ((14 : Fin 16), (8 : Fin 16)), ((14 : Fin 16), (11 : Fin 16)), ((15 : Fin 16), (0 : Fin 16)), ((15 : Fin 16), (1 : Fin 16)), ((15 : Fin 16), (2 : Fin 16)), ((15 : Fin 16), (3 : Fin 16)), ((15 : Fin 16), (4 : Fin 16)), ((15 : Fin 16), (7 : Fin 16)), ((15 : Fin 16), (8 : Fin 16)), ((15 : Fin 16), (9 : Fin 16))]

theorem base0_0194_unknowns : base0_0194.unknownList = base0_0194_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0194_leaf : List (Row 16 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.cap 4), 1), (.pos (.cap 5), 1), (.pos (.cap 6), 1),
    (.pos (.paircap 11 14), 1), (.pos (.paircap 12 13), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 4),
    (.pos (.impossibleFloor {0, 2} [0, 1, 3, 8]), 4), (.pos (.floor {1, 3} [0, 2, 4, 9]), 1), (.pos (.floor {2, 3} [0, 3, 4]), 1),
    (.pos (.floor {2, 4} [0, 3, 5, 11]), 1), (.pos (.floor {3, 4} [0, 4, 5, 13]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 1),
    (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 10, 12]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 10, 14]), 1), (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 11, 12, 13, 14, 15]), 1),
    (.pos (.contact 0 1), 3), (.pos (.contact 0 2), 1), (.pos (.contact 0 5), 1),
    (.pos (.nosilent 0 7 1 2), 3), (.pos (.nosilent 0 8 1 3), 3), (.pos (.pair 1 5 (none : Option (Fin 16))), 1),
    (.pos (.nosilent 0 9 2 4), 2), (.pos (.sees 0 4 [5, 11, 13, 15]), 1), (.pos (.sees 0 5 [6, 10, 12, 14, 15]), 2),
    (.pos (.sees 2 4 [5, 11, 13, 15]), 1), (.pos (.sees 4 0 [1, 7, 8]), 1), (.pos (.sees 5 1 [2, 7, 9, 10]), 1),
    (.pos (.sees 6 0 [1, 7, 8]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0194_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [533], [25], [2089], [8241], [399], [5197], [18005], [63609], [], [], [], [], [], [], [], [43040], [54336], [43040], [386], [1668], [386]]

/-- The masks are those of the entries. -/
theorem base0_0194_leafM_ok : base0_0194_leafM = base0_0194_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0194_plainE : base0_0194.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0194_inj : Function.Injective base0_0194.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0194_ok : Leaf.okPart base0_0194 [] base0_0194_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0194_chunk0 : Leaf.unkPartM base0_0194_leaf base0_0194_leafM (List.take 32 base0_0194_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0194_chunk1 : Leaf.unkPartM base0_0194_leaf base0_0194_leafM (List.take 32 (List.drop 32 base0_0194_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0194_chunk2 : Leaf.unkPartM base0_0194_leaf base0_0194_leafM (List.take 32 (List.drop 64 base0_0194_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0194_chunk3 : Leaf.unkPartM base0_0194_leaf base0_0194_leafM (List.take 32 (List.drop 96 base0_0194_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0194_chunk4 : Leaf.unkPartM base0_0194_leaf base0_0194_leafM (List.take 32 (List.drop 128 base0_0194_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 5. -/
theorem base0_0194_chunk5 : Leaf.unkPartM base0_0194_leaf base0_0194_leafM (List.take 32 (List.drop 160 base0_0194_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0194_rest : Leaf.restPart base0_0194 base0_0194_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0194_checked : Leaf.check base0_0194 [] base0_0194_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0194) (ok := base0_0194_leaf) (chunks := [(List.take 32 base0_0194_U), (List.take 32 (List.drop 32 base0_0194_U)), (List.take 32 (List.drop 64 base0_0194_U)), (List.take 32 (List.drop 96 base0_0194_U)), (List.take 32 (List.drop 128 base0_0194_U)), (List.take 32 (List.drop 160 base0_0194_U))]) base0_0194_ok rfl ?_ base0_0194_leafM_ok ?_ base0_0194_rest
  · rw [base0_0194_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0194_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0194_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0194_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0194_chunk3
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0194_chunk4
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0194_chunk5

/-- The labels, the sizes of their classes and the ordered edge total of
representative 195. A private group that is empty is not listed. -/
def base0_0195 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {1, 5}, {2, 5}, {3, 4}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 2, 2, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0195_nz : NeZero base0_0195.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0195_U : List (Fin base0_0195.n × Fin base0_0195.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base0_0195_unknowns : base0_0195.unknownList = base0_0195_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0195_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 4), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1),
    (.pos (.impossibleFloor {0, 2} [0, 1, 3, 8]), 1), (.pos (.floor {1, 3} [0, 2, 4, 9]), 1), (.pos (.floor {3, 4} [0, 4, 5, 12]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.nosilent 0 8 1 3), 1), (.pos (.pair 3 4 (none : Option (Fin 14))), 1), (.pos (.sees 0 5 [6, 10, 11, 13]), 1),
    (.pos (.sees 4 0 [1, 7, 8]), 1), (.pos (.sees 4 5 [6, 10, 11, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0195_leafM : List (List ℕ) :=
  [[], [], [], [], [533], [4145], [], [], [], [], [], [11328], [386], [11328]]

/-- The masks are those of the entries. -/
theorem base0_0195_leafM_ok : base0_0195_leafM = base0_0195_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0195_plainE : base0_0195.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0195_inj : Function.Injective base0_0195.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0195_ok : Leaf.okPart base0_0195 [] base0_0195_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0195_chunk0 : Leaf.unkPartM base0_0195_leaf base0_0195_leafM (List.take 32 base0_0195_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0195_chunk1 : Leaf.unkPartM base0_0195_leaf base0_0195_leafM (List.take 32 (List.drop 32 base0_0195_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0195_chunk2 : Leaf.unkPartM base0_0195_leaf base0_0195_leafM (List.take 32 (List.drop 64 base0_0195_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0195_chunk3 : Leaf.unkPartM base0_0195_leaf base0_0195_leafM (List.take 32 (List.drop 96 base0_0195_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0195_chunk4 : Leaf.unkPartM base0_0195_leaf base0_0195_leafM (List.take 32 (List.drop 128 base0_0195_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0195_rest : Leaf.restPart base0_0195 base0_0195_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0195_checked : Leaf.check base0_0195 [] base0_0195_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0195) (ok := base0_0195_leaf) (chunks := [(List.take 32 base0_0195_U), (List.take 32 (List.drop 32 base0_0195_U)), (List.take 32 (List.drop 64 base0_0195_U)), (List.take 32 (List.drop 96 base0_0195_U)), (List.take 32 (List.drop 128 base0_0195_U))]) base0_0195_ok rfl ?_ base0_0195_leafM_ok ?_ base0_0195_rest
  · rw [base0_0195_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0195_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0195_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0195_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0195_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0195_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 196. A private group that is empty is not listed. -/
def base0_0196 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 4}, {2, 4}, {2, 5}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 2, 1, 1, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0196_nz : NeZero base0_0196.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0196_U : List (Fin base0_0196.n × Fin base0_0196.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base0_0196_unknowns : base0_0196.unknownList = base0_0196_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0196_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.cap 5), 1), (.pos (.cap 6), 1), (.pos (.paircap 4 6), 2),
    (.pos (.paircap 4 11), 1), (.pos (.paircap 6 7), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 4),
    (.pos (.impossibleFloor {0, 2} [0, 1, 3, 8]), 4), (.pos (.floor {1, 3} [0, 2, 4]), 1), (.pos (.floor {1, 4} [0, 2, 5, 9]), 1),
    (.pos (.floor {3, 5} [0, 4, 6, 12]), 2), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 1), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9, 10]), 1),
    (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 12]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 10, 11, 13]), 1), (.pos (.contact 0 1), 3),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 2), 3),
    (.pos (.nosilent 0 8 1 3), 3), (.pos (.sees 0 4 [5, 9, 10, 13]), 2), (.pos (.sees 0 5 [6, 11, 12, 13]), 1),
    (.pos (.sees 2 5 [6, 11, 12, 13]), 1), (.pos (.sees 5 0 [1, 7, 8]), 1), (.pos (.sees 5 3 [4, 12]), 1),
    (.pos (.sees 6 0 [1, 7, 8]), 1), (.pos (.sees 6 1 [2, 7, 9]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0196_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [21], [549], [4177], [399], [1581], [6233], [11369], [], [], [], [], [], [9760], [14400], [14400], [386], [4112], [386], [644]]

/-- The masks are those of the entries. -/
theorem base0_0196_leafM_ok : base0_0196_leafM = base0_0196_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0196_plainE : base0_0196.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0196_inj : Function.Injective base0_0196.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0196_ok : Leaf.okPart base0_0196 [] base0_0196_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0196_chunk0 : Leaf.unkPartM base0_0196_leaf base0_0196_leafM (List.take 32 base0_0196_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0196_chunk1 : Leaf.unkPartM base0_0196_leaf base0_0196_leafM (List.take 32 (List.drop 32 base0_0196_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0196_chunk2 : Leaf.unkPartM base0_0196_leaf base0_0196_leafM (List.take 32 (List.drop 64 base0_0196_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0196_chunk3 : Leaf.unkPartM base0_0196_leaf base0_0196_leafM (List.take 32 (List.drop 96 base0_0196_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0196_chunk4 : Leaf.unkPartM base0_0196_leaf base0_0196_leafM (List.take 32 (List.drop 128 base0_0196_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0196_rest : Leaf.restPart base0_0196 base0_0196_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0196_checked : Leaf.check base0_0196 [] base0_0196_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0196) (ok := base0_0196_leaf) (chunks := [(List.take 32 base0_0196_U), (List.take 32 (List.drop 32 base0_0196_U)), (List.take 32 (List.drop 64 base0_0196_U)), (List.take 32 (List.drop 96 base0_0196_U)), (List.take 32 (List.drop 128 base0_0196_U))]) base0_0196_ok rfl ?_ base0_0196_leafM_ok ?_ base0_0196_rest
  · rw [base0_0196_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0196_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0196_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0196_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0196_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0196_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 197. A private group that is empty is not listed. -/
def base0_0197 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 2, 2, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0197_nz : NeZero base0_0197.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0197_U : List (Fin base0_0197.n × Fin base0_0197.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base0_0197_unknowns : base0_0197.unknownList = base0_0197_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0197_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.cap 4), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 8]), 2),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 11]), 1),
    (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 12]), 1), (.pos (.contact 0 1), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.nosilent 0 8 1 3), 1), (.pos (.sees 0 4 [5, 9, 11, 13]), 1), (.pos (.sees 0 5 [6, 10, 12, 13]), 1),
    (.pos (.sees 2 5 [6, 10, 12, 13]), 1), (.pos (.sees 3 4 [5, 9, 11, 13]), 1), (.pos (.sees 4 0 [1, 7, 8]), 1),
    (.pos (.sees 13 3 [4, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0197_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [399], [29], [2613], [5209], [], [], [], [10784], [13376], [13376], [10784], [386], [6160]]

/-- The masks are those of the entries. -/
theorem base0_0197_leafM_ok : base0_0197_leafM = base0_0197_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0197_plainE : base0_0197.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0197_inj : Function.Injective base0_0197.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0197_ok : Leaf.okPart base0_0197 [] base0_0197_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0197_chunk0 : Leaf.unkPartM base0_0197_leaf base0_0197_leafM (List.take 32 base0_0197_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0197_chunk1 : Leaf.unkPartM base0_0197_leaf base0_0197_leafM (List.take 32 (List.drop 32 base0_0197_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0197_chunk2 : Leaf.unkPartM base0_0197_leaf base0_0197_leafM (List.take 32 (List.drop 64 base0_0197_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0197_chunk3 : Leaf.unkPartM base0_0197_leaf base0_0197_leafM (List.take 32 (List.drop 96 base0_0197_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0197_chunk4 : Leaf.unkPartM base0_0197_leaf base0_0197_leafM (List.take 32 (List.drop 128 base0_0197_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0197_rest : Leaf.restPart base0_0197 base0_0197_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0197_checked : Leaf.check base0_0197 [] base0_0197_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0197) (ok := base0_0197_leaf) (chunks := [(List.take 32 base0_0197_U), (List.take 32 (List.drop 32 base0_0197_U)), (List.take 32 (List.drop 64 base0_0197_U)), (List.take 32 (List.drop 96 base0_0197_U)), (List.take 32 (List.drop 128 base0_0197_U))]) base0_0197_ok rfl ?_ base0_0197_leafM_ok ?_ base0_0197_rest
  · rw [base0_0197_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0197_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0197_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0197_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0197_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0197_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 198. A private group that is empty is not listed. -/
def base0_0198 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 4}, {1, 5}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0198_nz : NeZero base0_0198.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0198_U : List (Fin base0_0198.n × Fin base0_0198.n) :=
  [((0 : Fin 16), (0 : Fin 16)), ((0 : Fin 16), (1 : Fin 16)), ((0 : Fin 16), (2 : Fin 16)), ((0 : Fin 16), (3 : Fin 16)), ((0 : Fin 16), (4 : Fin 16)), ((0 : Fin 16), (5 : Fin 16)), ((0 : Fin 16), (6 : Fin 16)), ((0 : Fin 16), (7 : Fin 16)), ((0 : Fin 16), (8 : Fin 16)), ((0 : Fin 16), (9 : Fin 16)), ((0 : Fin 16), (10 : Fin 16)), ((0 : Fin 16), (11 : Fin 16)), ((0 : Fin 16), (12 : Fin 16)), ((0 : Fin 16), (13 : Fin 16)), ((0 : Fin 16), (14 : Fin 16)), ((0 : Fin 16), (15 : Fin 16)), ((1 : Fin 16), (0 : Fin 16)), ((1 : Fin 16), (2 : Fin 16)), ((1 : Fin 16), (3 : Fin 16)), ((1 : Fin 16), (4 : Fin 16)), ((1 : Fin 16), (5 : Fin 16)), ((1 : Fin 16), (6 : Fin 16)), ((1 : Fin 16), (9 : Fin 16)), ((1 : Fin 16), (10 : Fin 16)), ((1 : Fin 16), (11 : Fin 16)), ((1 : Fin 16), (12 : Fin 16)), ((1 : Fin 16), (13 : Fin 16)), ((1 : Fin 16), (14 : Fin 16)), ((1 : Fin 16), (15 : Fin 16)), ((2 : Fin 16), (0 : Fin 16)), ((2 : Fin 16), (1 : Fin 16)), ((2 : Fin 16), (3 : Fin 16)), ((2 : Fin 16), (4 : Fin 16)), ((2 : Fin 16), (5 : Fin 16)), ((2 : Fin 16), (6 : Fin 16)), ((2 : Fin 16), (8 : Fin 16)), ((2 : Fin 16), (11 : Fin 16)), ((2 : Fin 16), (12 : Fin 16)), ((2 : Fin 16), (13 : Fin 16)), ((2 : Fin 16), (14 : Fin 16)), ((2 : Fin 16), (15 : Fin 16)), ((3 : Fin 16), (0 : Fin 16)), ((3 : Fin 16), (1 : Fin 16)), ((3 : Fin 16), (2 : Fin 16)), ((3 : Fin 16), (4 : Fin 16)), ((3 : Fin 16), (5 : Fin 16)), ((3 : Fin 16), (6 : Fin 16)), ((3 : Fin 16), (7 : Fin 16)), ((3 : Fin 16), (9 : Fin 16)), ((3 : Fin 16), (10 : Fin 16)), ((3 : Fin 16), (13 : Fin 16)), ((3 : Fin 16), (14 : Fin 16)), ((3 : Fin 16), (15 : Fin 16)), ((4 : Fin 16), (0 : Fin 16)), ((4 : Fin 16), (1 : Fin 16)), ((4 : Fin 16), (2 : Fin 16)), ((4 : Fin 16), (3 : Fin 16)), ((4 : Fin 16), (5 : Fin 16)), ((4 : Fin 16), (6 : Fin 16)), ((4 : Fin 16), (7 : Fin 16)), ((4 : Fin 16), (8 : Fin 16)), ((4 : Fin 16), (9 : Fin 16)), ((4 : Fin 16), (10 : Fin 16)), ((4 : Fin 16), (11 : Fin 16)), ((4 : Fin 16), (12 : Fin 16)), ((4 : Fin 16), (15 : Fin 16)), ((5 : Fin 16), (0 : Fin 16)), ((5 : Fin 16), (1 : Fin 16)), ((5 : Fin 16), (2 : Fin 16)), ((5 : Fin 16), (3 : Fin 16)), ((5 : Fin 16), (4 : Fin 16)), ((5 : Fin 16), (6 : Fin 16)), ((5 : Fin 16), (7 : Fin 16)), ((5 : Fin 16), (8 : Fin 16)), ((5 : Fin 16), (10 : Fin 16)), ((5 : Fin 16), (12 : Fin 16)), ((5 : Fin 16), (14 : Fin 16)), ((6 : Fin 16), (0 : Fin 16)), ((6 : Fin 16), (1 : Fin 16)), ((6 : Fin 16), (2 : Fin 16)), ((6 : Fin 16), (3 : Fin 16)), ((6 : Fin 16), (4 : Fin 16)), ((6 : Fin 16), (5 : Fin 16)), ((6 : Fin 16), (7 : Fin 16)), ((6 : Fin 16), (8 : Fin 16)), ((6 : Fin 16), (9 : Fin 16)), ((6 : Fin 16), (11 : Fin 16)), ((6 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (0 : Fin 16)), ((7 : Fin 16), (3 : Fin 16)), ((7 : Fin 16), (4 : Fin 16)), ((7 : Fin 16), (5 : Fin 16)), ((7 : Fin 16), (6 : Fin 16)), ((7 : Fin 16), (11 : Fin 16)), ((7 : Fin 16), (12 : Fin 16)), ((7 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (14 : Fin 16)), ((7 : Fin 16), (15 : Fin 16)), ((8 : Fin 16), (0 : Fin 16)), ((8 : Fin 16), (2 : Fin 16)), ((8 : Fin 16), (4 : Fin 16)), ((8 : Fin 16), (5 : Fin 16)), ((8 : Fin 16), (6 : Fin 16)), ((8 : Fin 16), (9 : Fin 16)), ((8 : Fin 16), (10 : Fin 16)), ((8 : Fin 16), (13 : Fin 16)), ((8 : Fin 16), (14 : Fin 16)), ((8 : Fin 16), (15 : Fin 16)), ((9 : Fin 16), (0 : Fin 16)), ((9 : Fin 16), (1 : Fin 16)), ((9 : Fin 16), (3 : Fin 16)), ((9 : Fin 16), (4 : Fin 16)), ((9 : Fin 16), (6 : Fin 16)), ((9 : Fin 16), (8 : Fin 16)), ((9 : Fin 16), (12 : Fin 16)), ((9 : Fin 16), (14 : Fin 16)), ((10 : Fin 16), (0 : Fin 16)), ((10 : Fin 16), (1 : Fin 16)), ((10 : Fin 16), (3 : Fin 16)), ((10 : Fin 16), (4 : Fin 16)), ((10 : Fin 16), (5 : Fin 16)), ((10 : Fin 16), (8 : Fin 16)), ((10 : Fin 16), (11 : Fin 16)), ((10 : Fin 16), (13 : Fin 16)), ((11 : Fin 16), (0 : Fin 16)), ((11 : Fin 16), (1 : Fin 16)), ((11 : Fin 16), (2 : Fin 16)), ((11 : Fin 16), (4 : Fin 16)), ((11 : Fin 16), (6 : Fin 16)), ((11 : Fin 16), (7 : Fin 16)), ((11 : Fin 16), (10 : Fin 16)), ((11 : Fin 16), (14 : Fin 16)), ((12 : Fin 16), (0 : Fin 16)), ((12 : Fin 16), (1 : Fin 16)), ((12 : Fin 16), (2 : Fin 16)), ((12 : Fin 16), (4 : Fin 16)), ((12 : Fin 16), (5 : Fin 16)), ((12 : Fin 16), (7 : Fin 16)), ((12 : Fin 16), (9 : Fin 16)), ((12 : Fin 16), (13 : Fin 16)), ((13 : Fin 16), (0 : Fin 16)), ((13 : Fin 16), (1 : Fin 16)), ((13 : Fin 16), (2 : Fin 16)), ((13 : Fin 16), (3 : Fin 16)), ((13 : Fin 16), (6 : Fin 16)), ((13 : Fin 16), (7 : Fin 16)), ((13 : Fin 16), (8 : Fin 16)), ((13 : Fin 16), (10 : Fin 16)), ((13 : Fin 16), (12 : Fin 16)), ((14 : Fin 16), (0 : Fin 16)), ((14 : Fin 16), (1 : Fin 16)), ((14 : Fin 16), (2 : Fin 16)), ((14 : Fin 16), (3 : Fin 16)), ((14 : Fin 16), (5 : Fin 16)), ((14 : Fin 16), (7 : Fin 16)), ((14 : Fin 16), (8 : Fin 16)), ((14 : Fin 16), (9 : Fin 16)), ((14 : Fin 16), (11 : Fin 16)), ((15 : Fin 16), (0 : Fin 16)), ((15 : Fin 16), (1 : Fin 16)), ((15 : Fin 16), (2 : Fin 16)), ((15 : Fin 16), (3 : Fin 16)), ((15 : Fin 16), (4 : Fin 16)), ((15 : Fin 16), (7 : Fin 16)), ((15 : Fin 16), (8 : Fin 16))]

theorem base0_0198_unknowns : base0_0198.unknownList = base0_0198_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0198_leaf : List (Row 16 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.cap 4), 1), (.pos (.cap 5), 1), (.pos (.cap 6), 1),
    (.pos (.paircap 9 12), 1), (.pos (.paircap 10 11), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 3),
    (.pos (.impossibleFloor {0, 2} [0, 1, 3, 8]), 3), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 13]), 1),
    (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 10, 14]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 11, 13]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 12, 14]), 1),
    (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 9, 10, 11, 12, 15]), 1), (.pos (.contact 0 1), 2), (.pos (.nosilent 0 7 1 2), 2),
    (.pos (.nosilent 0 8 1 3), 2), (.pos (.sees 0 4 [5, 9, 11, 13, 15]), 1), (.pos (.sees 0 5 [6, 10, 12, 14, 15]), 1),
    (.pos (.sees 4 0 [1, 7, 8]), 1), (.pos (.sees 5 0 [1, 7, 8]), 1), (.pos (.sees 6 0 [1, 7, 8]), 1),
    (.pos (.sees 15 3 [4, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0198_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [399], [8757], [17493], [10297], [20569], [40557], [], [], [], [43552], [54336], [386], [386], [386], [24592]]

/-- The masks are those of the entries. -/
theorem base0_0198_leafM_ok : base0_0198_leafM = base0_0198_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0198_plainE : base0_0198.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0198_inj : Function.Injective base0_0198.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0198_ok : Leaf.okPart base0_0198 [] base0_0198_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0198_chunk0 : Leaf.unkPartM base0_0198_leaf base0_0198_leafM (List.take 32 base0_0198_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0198_chunk1 : Leaf.unkPartM base0_0198_leaf base0_0198_leafM (List.take 32 (List.drop 32 base0_0198_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0198_chunk2 : Leaf.unkPartM base0_0198_leaf base0_0198_leafM (List.take 32 (List.drop 64 base0_0198_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0198_chunk3 : Leaf.unkPartM base0_0198_leaf base0_0198_leafM (List.take 32 (List.drop 96 base0_0198_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0198_chunk4 : Leaf.unkPartM base0_0198_leaf base0_0198_leafM (List.take 32 (List.drop 128 base0_0198_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 5. -/
theorem base0_0198_chunk5 : Leaf.unkPartM base0_0198_leaf base0_0198_leafM (List.take 32 (List.drop 160 base0_0198_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0198_rest : Leaf.restPart base0_0198 base0_0198_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0198_checked : Leaf.check base0_0198 [] base0_0198_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0198) (ok := base0_0198_leaf) (chunks := [(List.take 32 base0_0198_U), (List.take 32 (List.drop 32 base0_0198_U)), (List.take 32 (List.drop 64 base0_0198_U)), (List.take 32 (List.drop 96 base0_0198_U)), (List.take 32 (List.drop 128 base0_0198_U)), (List.take 32 (List.drop 160 base0_0198_U))]) base0_0198_ok rfl ?_ base0_0198_leafM_ok ?_ base0_0198_rest
  · rw [base0_0198_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0198_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0198_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0198_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0198_chunk3
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0198_chunk4
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0198_chunk5

/-- The labels, the sizes of their classes and the ordered edge total of
representative 199. A private group that is empty is not listed. -/
def base0_0199 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 4}, {1, 5}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 2, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0199_nz : NeZero base0_0199.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0199_U : List (Fin base0_0199.n × Fin base0_0199.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (12 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (6 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (11 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15))]

theorem base0_0199_unknowns : base0_0199.unknownList = base0_0199_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0199_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 5), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1),
    (.pos (.impossibleFloor {0, 2} [0, 1, 3, 8]), 1), (.pos (.floor {1, 4} [0, 2, 5, 9]), 1), (.pos (.floor {3, 4} [0, 4, 5, 12]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.nosilent 0 8 1 3), 1), (.pos (.sees 0 5 [6, 10, 11, 13, 14]), 1), (.pos (.sees 5 0 [1, 7, 8]), 1),
    (.pos (.sees 5 5 [6, 10, 11, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0199_leafM : List (List ℕ) :=
  [[], [], [], [], [549], [4145], [], [], [], [], [27712], [386], [27712]]

/-- The masks are those of the entries. -/
theorem base0_0199_leafM_ok : base0_0199_leafM = base0_0199_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0199_plainE : base0_0199.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0199_inj : Function.Injective base0_0199.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0199_ok : Leaf.okPart base0_0199 [] base0_0199_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0199_chunk0 : Leaf.unkPartM base0_0199_leaf base0_0199_leafM (List.take 32 base0_0199_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0199_chunk1 : Leaf.unkPartM base0_0199_leaf base0_0199_leafM (List.take 32 (List.drop 32 base0_0199_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0199_chunk2 : Leaf.unkPartM base0_0199_leaf base0_0199_leafM (List.take 32 (List.drop 64 base0_0199_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0199_chunk3 : Leaf.unkPartM base0_0199_leaf base0_0199_leafM (List.take 32 (List.drop 96 base0_0199_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0199_chunk4 : Leaf.unkPartM base0_0199_leaf base0_0199_leafM (List.take 32 (List.drop 128 base0_0199_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0199_rest : Leaf.restPart base0_0199 base0_0199_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0199_checked : Leaf.check base0_0199 [] base0_0199_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0199) (ok := base0_0199_leaf) (chunks := [(List.take 32 base0_0199_U), (List.take 32 (List.drop 32 base0_0199_U)), (List.take 32 (List.drop 64 base0_0199_U)), (List.take 32 (List.drop 96 base0_0199_U)), (List.take 32 (List.drop 128 base0_0199_U))]) base0_0199_ok rfl ?_ base0_0199_leafM_ok ?_ base0_0199_rest
  · rw [base0_0199_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0199_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0199_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0199_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0199_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0199_chunk4

end Erdos151
