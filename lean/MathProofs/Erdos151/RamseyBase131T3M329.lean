import MathProofs.Erdos151.RamseyClassFast

/-! Representatives 6580 to 6599 of the count triple (7, 19, 37) at 131 edges.
Every representative is a configuration with one leaf whose certificate the kernel
checks in parts: the entries, the unknowns in chunks (by the values of their positions and
the bit masks of their lists), and the remaining conditions. The unknowns are listed once;
the chunks are cuts of that list. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
representative 6580. A private group that is empty is not listed. -/
def base3_6580 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 5}, {2, 5}, {3, 4}, {4, 5}, {1, 2, 3}, {1, 3, 4}],
   [7, 4, 4, 3, 3, 3, 2, 1, 2, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_6580_nz : NeZero base3_6580.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_6580_U : List (Fin base3_6580.n × Fin base3_6580.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base3_6580_unknowns : base3_6580.unknownList = base3_6580_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_6580_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 1), 1), (.pos (.cap 3), 1),
    (.pos (.cap 5), 1), (.pos (.cap 6), 1), (.pos (.floor {0, 2} [0, 1, 3, 7]), 1),
    (.pos (.floor {0, 4} [0, 1, 5]), 1), (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 7, 8, 9]), 1), (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 8, 11]), 1),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 9, 11]), 1), (.pos (.contact 0 2), 3),
    (.pos (.pair 1 2 (none : Option (Fin 14))), 1), (.pos (.nosilent 0 7 1 3), 1), (.pos (.pair 2 6 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 3 [4, 10, 12, 13]), 2), (.pos (.sees 0 5 [6, 8, 9, 11]), 1), (.pos (.sees 1 3 [4, 10, 12, 13]), 1),
    (.pos (.sees 3 1 [2, 12, 13]), 1), (.pos (.sees 5 1 [2, 12, 13]), 1), (.pos (.sees 6 3 [4, 10, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_6580_leafM : List (List ℕ) :=
  [[], [], [], [], [], [139], [35], [971], [2403], [1081], [2665], [], [], [], [], [13328], [2880], [13328], [12292], [12292], [13328]]

/-- The masks are those of the entries. -/
theorem base3_6580_leafM_ok : base3_6580_leafM = base3_6580_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_6580_plainE : base3_6580.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_6580_inj : Function.Injective base3_6580.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_6580_ok : Leaf.okPart base3_6580 [] base3_6580_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_6580_chunk0 : Leaf.unkPartM base3_6580_leaf base3_6580_leafM (List.take 32 base3_6580_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_6580_chunk1 : Leaf.unkPartM base3_6580_leaf base3_6580_leafM (List.take 32 (List.drop 32 base3_6580_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_6580_chunk2 : Leaf.unkPartM base3_6580_leaf base3_6580_leafM (List.take 32 (List.drop 64 base3_6580_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_6580_chunk3 : Leaf.unkPartM base3_6580_leaf base3_6580_leafM (List.take 32 (List.drop 96 base3_6580_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_6580_rest : Leaf.restPart base3_6580 base3_6580_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_6580_checked : Leaf.check base3_6580 [] base3_6580_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_6580) (ok := base3_6580_leaf) (chunks := [(List.take 32 base3_6580_U), (List.take 32 (List.drop 32 base3_6580_U)), (List.take 32 (List.drop 64 base3_6580_U)), (List.take 32 (List.drop 96 base3_6580_U))]) base3_6580_ok rfl ?_ base3_6580_leafM_ok ?_ base3_6580_rest
  · rw [base3_6580_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6580_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6580_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6580_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_6580_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 6581. A private group that is empty is not listed. -/
def base3_6581 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 5}, {1, 5}, {3, 4}, {3, 5}, {4, 5}, {1, 2, 3}, {1, 2, 4}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_6581_nz : NeZero base3_6581.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_6581_U : List (Fin base3_6581.n × Fin base3_6581.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (14 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (14 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (13 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (6 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (12 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (6 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (11 : Fin 15))]

theorem base3_6581_unknowns : base3_6581.unknownList = base3_6581_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_6581_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.sees 0 2 [3, 7, 13, 14]), 1),
    (.pos (.sees 0 5 [6, 8, 9, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_6581_leafM : List (List ℕ) :=
  [[], [17], [33], [], [], [24712], [6976]]

/-- The masks are those of the entries. -/
theorem base3_6581_leafM_ok : base3_6581_leafM = base3_6581_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_6581_plainE : base3_6581.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_6581_inj : Function.Injective base3_6581.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_6581_ok : Leaf.okPart base3_6581 [] base3_6581_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_6581_chunk0 : Leaf.unkPartM base3_6581_leaf base3_6581_leafM (List.take 32 base3_6581_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_6581_chunk1 : Leaf.unkPartM base3_6581_leaf base3_6581_leafM (List.take 32 (List.drop 32 base3_6581_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_6581_chunk2 : Leaf.unkPartM base3_6581_leaf base3_6581_leafM (List.take 32 (List.drop 64 base3_6581_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_6581_chunk3 : Leaf.unkPartM base3_6581_leaf base3_6581_leafM (List.take 32 (List.drop 96 base3_6581_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_6581_chunk4 : Leaf.unkPartM base3_6581_leaf base3_6581_leafM (List.take 32 (List.drop 128 base3_6581_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_6581_rest : Leaf.restPart base3_6581 base3_6581_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_6581_checked : Leaf.check base3_6581 [] base3_6581_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_6581) (ok := base3_6581_leaf) (chunks := [(List.take 32 base3_6581_U), (List.take 32 (List.drop 32 base3_6581_U)), (List.take 32 (List.drop 64 base3_6581_U)), (List.take 32 (List.drop 96 base3_6581_U)), (List.take 32 (List.drop 128 base3_6581_U))]) base3_6581_ok rfl ?_ base3_6581_leafM_ok ?_ base3_6581_rest
  · rw [base3_6581_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6581_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6581_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6581_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6581_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_6581_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 6582. A private group that is empty is not listed. -/
def base3_6582 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 5}, {2, 3}, {3, 5}, {4, 5}, {1, 2, 3}, {1, 2, 4}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_6582_nz : NeZero base3_6582.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_6582_U : List (Fin base3_6582.n × Fin base3_6582.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (10 : Fin 14))]

theorem base3_6582_unknowns : base3_6582.unknownList = base3_6582_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_6582_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.sees 0 2 [3, 7, 9, 12, 13]), 1),
    (.pos (.sees 0 5 [6, 8, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_6582_leafM : List (List ℕ) :=
  [[], [17], [33], [], [], [12936], [3392]]

/-- The masks are those of the entries. -/
theorem base3_6582_leafM_ok : base3_6582_leafM = base3_6582_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_6582_plainE : base3_6582.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_6582_inj : Function.Injective base3_6582.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_6582_ok : Leaf.okPart base3_6582 [] base3_6582_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_6582_chunk0 : Leaf.unkPartM base3_6582_leaf base3_6582_leafM (List.take 32 base3_6582_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_6582_chunk1 : Leaf.unkPartM base3_6582_leaf base3_6582_leafM (List.take 32 (List.drop 32 base3_6582_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_6582_chunk2 : Leaf.unkPartM base3_6582_leaf base3_6582_leafM (List.take 32 (List.drop 64 base3_6582_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_6582_chunk3 : Leaf.unkPartM base3_6582_leaf base3_6582_leafM (List.take 32 (List.drop 96 base3_6582_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_6582_rest : Leaf.restPart base3_6582 base3_6582_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_6582_checked : Leaf.check base3_6582 [] base3_6582_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_6582) (ok := base3_6582_leaf) (chunks := [(List.take 32 base3_6582_U), (List.take 32 (List.drop 32 base3_6582_U)), (List.take 32 (List.drop 64 base3_6582_U)), (List.take 32 (List.drop 96 base3_6582_U))]) base3_6582_ok rfl ?_ base3_6582_leafM_ok ?_ base3_6582_rest
  · rw [base3_6582_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6582_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6582_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6582_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_6582_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 6583. A private group that is empty is not listed. -/
def base3_6583 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 5}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {1, 2, 3}, {1, 2, 4}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_6583_nz : NeZero base3_6583.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_6583_U : List (Fin base3_6583.n × Fin base3_6583.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (14 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (14 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (13 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (6 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (12 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (6 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (11 : Fin 15))]

theorem base3_6583_unknowns : base3_6583.unknownList = base3_6583_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_6583_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.floor {2} [0, 3]), 2), (.pos (.floor {3} [0, 4]), 2),
    (.pos (.floor {4} [0, 5]), 2), (.pos (.contact 0 1), 3), (.pos (.contact 0 2), 3),
    (.pos (.contact 0 6), 1), (.pos (.nosilent 0 7 1 3), 2), (.pos (.sees 0 2 [3, 7, 9, 13, 14]), 1),
    (.pos (.sees 0 3 [4, 10, 11, 13]), 1), (.pos (.sees 0 4 [5, 10, 12, 14]), 1), (.pos (.sees 0 5 [6, 8, 9, 11, 12]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_6583_leafM : List (List ℕ) :=
  [[], [9], [17], [33], [], [], [], [], [25224], [11280], [21536], [6976]]

/-- The masks are those of the entries. -/
theorem base3_6583_leafM_ok : base3_6583_leafM = base3_6583_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_6583_plainE : base3_6583.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_6583_inj : Function.Injective base3_6583.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_6583_ok : Leaf.okPart base3_6583 [] base3_6583_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_6583_chunk0 : Leaf.unkPartM base3_6583_leaf base3_6583_leafM (List.take 32 base3_6583_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_6583_chunk1 : Leaf.unkPartM base3_6583_leaf base3_6583_leafM (List.take 32 (List.drop 32 base3_6583_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_6583_chunk2 : Leaf.unkPartM base3_6583_leaf base3_6583_leafM (List.take 32 (List.drop 64 base3_6583_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_6583_chunk3 : Leaf.unkPartM base3_6583_leaf base3_6583_leafM (List.take 32 (List.drop 96 base3_6583_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_6583_chunk4 : Leaf.unkPartM base3_6583_leaf base3_6583_leafM (List.take 32 (List.drop 128 base3_6583_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_6583_rest : Leaf.restPart base3_6583 base3_6583_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_6583_checked : Leaf.check base3_6583 [] base3_6583_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_6583) (ok := base3_6583_leaf) (chunks := [(List.take 32 base3_6583_U), (List.take 32 (List.drop 32 base3_6583_U)), (List.take 32 (List.drop 64 base3_6583_U)), (List.take 32 (List.drop 96 base3_6583_U)), (List.take 32 (List.drop 128 base3_6583_U))]) base3_6583_ok rfl ?_ base3_6583_leafM_ok ?_ base3_6583_rest
  · rw [base3_6583_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6583_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6583_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6583_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6583_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_6583_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 6584. A private group that is empty is not listed. -/
def base3_6584 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 5}, {3, 4}, {3, 5}, {4, 5}, {1, 2, 3}, {1, 2, 4}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 2, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_6584_nz : NeZero base3_6584.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_6584_U : List (Fin base3_6584.n × Fin base3_6584.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (10 : Fin 14))]

theorem base3_6584_unknowns : base3_6584.unknownList = base3_6584_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_6584_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.sees 0 2 [3, 7, 12, 13]), 1),
    (.pos (.sees 0 5 [6, 8, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_6584_leafM : List (List ℕ) :=
  [[], [17], [33], [], [], [12424], [3392]]

/-- The masks are those of the entries. -/
theorem base3_6584_leafM_ok : base3_6584_leafM = base3_6584_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_6584_plainE : base3_6584.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_6584_inj : Function.Injective base3_6584.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_6584_ok : Leaf.okPart base3_6584 [] base3_6584_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_6584_chunk0 : Leaf.unkPartM base3_6584_leaf base3_6584_leafM (List.take 32 base3_6584_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_6584_chunk1 : Leaf.unkPartM base3_6584_leaf base3_6584_leafM (List.take 32 (List.drop 32 base3_6584_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_6584_chunk2 : Leaf.unkPartM base3_6584_leaf base3_6584_leafM (List.take 32 (List.drop 64 base3_6584_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_6584_chunk3 : Leaf.unkPartM base3_6584_leaf base3_6584_leafM (List.take 32 (List.drop 96 base3_6584_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_6584_rest : Leaf.restPart base3_6584 base3_6584_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_6584_checked : Leaf.check base3_6584 [] base3_6584_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_6584) (ok := base3_6584_leaf) (chunks := [(List.take 32 base3_6584_U), (List.take 32 (List.drop 32 base3_6584_U)), (List.take 32 (List.drop 64 base3_6584_U)), (List.take 32 (List.drop 96 base3_6584_U))]) base3_6584_ok rfl ?_ base3_6584_leafM_ok ?_ base3_6584_rest
  · rw [base3_6584_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6584_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6584_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6584_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_6584_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 6585. A private group that is empty is not listed. -/
def base3_6585 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 5}, {3, 5}, {4, 5}, {1, 2, 3}, {1, 2, 4}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 2, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_6585_nz : NeZero base3_6585.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_6585_U : List (Fin base3_6585.n × Fin base3_6585.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (6 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (6 : Fin 13)), ((12 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (9 : Fin 13))]

theorem base3_6585_unknowns : base3_6585.unknownList = base3_6585_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_6585_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 6), 1), (.pos (.floor {3, 5} [0, 4, 6, 9]), 1),
    (.pos (.floor {4, 5} [0, 5, 6, 10]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.pair 1 6 (some 8 : Option (Fin 13))), 1), (.pos (.pair 2 6 (none : Option (Fin 13))), 1), (.pos (.sees 0 2 [3, 7, 11, 12]), 1),
    (.pos (.sees 6 2 [3, 7, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_6585_leafM : List (List ℕ) :=
  [[], [], [593], [1121], [], [], [], [], [6280], [6280]]

/-- The masks are those of the entries. -/
theorem base3_6585_leafM_ok : base3_6585_leafM = base3_6585_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_6585_plainE : base3_6585.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_6585_inj : Function.Injective base3_6585.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_6585_ok : Leaf.okPart base3_6585 [] base3_6585_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_6585_chunk0 : Leaf.unkPartM base3_6585_leaf base3_6585_leafM (List.take 32 base3_6585_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_6585_chunk1 : Leaf.unkPartM base3_6585_leaf base3_6585_leafM (List.take 32 (List.drop 32 base3_6585_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_6585_chunk2 : Leaf.unkPartM base3_6585_leaf base3_6585_leafM (List.take 32 (List.drop 64 base3_6585_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_6585_chunk3 : Leaf.unkPartM base3_6585_leaf base3_6585_leafM (List.take 32 (List.drop 96 base3_6585_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_6585_rest : Leaf.restPart base3_6585 base3_6585_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_6585_checked : Leaf.check base3_6585 [] base3_6585_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_6585) (ok := base3_6585_leaf) (chunks := [(List.take 32 base3_6585_U), (List.take 32 (List.drop 32 base3_6585_U)), (List.take 32 (List.drop 64 base3_6585_U)), (List.take 32 (List.drop 96 base3_6585_U))]) base3_6585_ok rfl ?_ base3_6585_leafM_ok ?_ base3_6585_rest
  · rw [base3_6585_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6585_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6585_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6585_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_6585_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 6586. A private group that is empty is not listed. -/
def base3_6586 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 5}, {1, 5}, {2, 3}, {4, 5}, {1, 2, 3}, {1, 3, 4}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_6586_nz : NeZero base3_6586.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_6586_U : List (Fin base3_6586.n × Fin base3_6586.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base3_6586_unknowns : base3_6586.unknownList = base3_6586_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_6586_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {2} [0, 3]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 3), 1),
    (.pos (.sees 0 3 [4, 10, 12, 13]), 1), (.pos (.sees 0 5 [6, 8, 9, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_6586_leafM : List (List ℕ) :=
  [[], [9], [33], [], [], [], [13328], [2880]]

/-- The masks are those of the entries. -/
theorem base3_6586_leafM_ok : base3_6586_leafM = base3_6586_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_6586_plainE : base3_6586.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_6586_inj : Function.Injective base3_6586.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_6586_ok : Leaf.okPart base3_6586 [] base3_6586_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_6586_chunk0 : Leaf.unkPartM base3_6586_leaf base3_6586_leafM (List.take 32 base3_6586_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_6586_chunk1 : Leaf.unkPartM base3_6586_leaf base3_6586_leafM (List.take 32 (List.drop 32 base3_6586_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_6586_chunk2 : Leaf.unkPartM base3_6586_leaf base3_6586_leafM (List.take 32 (List.drop 64 base3_6586_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_6586_chunk3 : Leaf.unkPartM base3_6586_leaf base3_6586_leafM (List.take 32 (List.drop 96 base3_6586_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_6586_rest : Leaf.restPart base3_6586 base3_6586_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_6586_checked : Leaf.check base3_6586 [] base3_6586_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_6586) (ok := base3_6586_leaf) (chunks := [(List.take 32 base3_6586_U), (List.take 32 (List.drop 32 base3_6586_U)), (List.take 32 (List.drop 64 base3_6586_U)), (List.take 32 (List.drop 96 base3_6586_U))]) base3_6586_ok rfl ?_ base3_6586_leafM_ok ?_ base3_6586_rest
  · rw [base3_6586_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6586_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6586_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6586_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_6586_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 6587. A private group that is empty is not listed. -/
def base3_6587 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 5}, {1, 5}, {2, 4}, {3, 5}, {4, 5}, {1, 2, 3}, {1, 3, 4}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_6587_nz : NeZero base3_6587.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_6587_U : List (Fin base3_6587.n × Fin base3_6587.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (14 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (13 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (6 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (12 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (6 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15))]

theorem base3_6587_unknowns : base3_6587.unknownList = base3_6587_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_6587_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.sees 0 2 [3, 7, 10, 13]), 1),
    (.pos (.sees 0 5 [6, 8, 9, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_6587_leafM : List (List ℕ) :=
  [[], [17], [33], [], [], [9352], [6976]]

/-- The masks are those of the entries. -/
theorem base3_6587_leafM_ok : base3_6587_leafM = base3_6587_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_6587_plainE : base3_6587.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_6587_inj : Function.Injective base3_6587.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_6587_ok : Leaf.okPart base3_6587 [] base3_6587_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_6587_chunk0 : Leaf.unkPartM base3_6587_leaf base3_6587_leafM (List.take 32 base3_6587_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_6587_chunk1 : Leaf.unkPartM base3_6587_leaf base3_6587_leafM (List.take 32 (List.drop 32 base3_6587_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_6587_chunk2 : Leaf.unkPartM base3_6587_leaf base3_6587_leafM (List.take 32 (List.drop 64 base3_6587_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_6587_chunk3 : Leaf.unkPartM base3_6587_leaf base3_6587_leafM (List.take 32 (List.drop 96 base3_6587_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_6587_chunk4 : Leaf.unkPartM base3_6587_leaf base3_6587_leafM (List.take 32 (List.drop 128 base3_6587_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_6587_rest : Leaf.restPart base3_6587 base3_6587_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_6587_checked : Leaf.check base3_6587 [] base3_6587_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_6587) (ok := base3_6587_leaf) (chunks := [(List.take 32 base3_6587_U), (List.take 32 (List.drop 32 base3_6587_U)), (List.take 32 (List.drop 64 base3_6587_U)), (List.take 32 (List.drop 96 base3_6587_U)), (List.take 32 (List.drop 128 base3_6587_U))]) base3_6587_ok rfl ?_ base3_6587_leafM_ok ?_ base3_6587_rest
  · rw [base3_6587_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6587_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6587_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6587_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6587_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_6587_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 6588. A private group that is empty is not listed. -/
def base3_6588 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 5}, {1, 5}, {2, 5}, {3, 4}, {4, 5}, {1, 2, 3}, {1, 3, 4}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_6588_nz : NeZero base3_6588.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_6588_U : List (Fin base3_6588.n × Fin base3_6588.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (14 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (14 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (13 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (6 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (12 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (6 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (10 : Fin 15))]

theorem base3_6588_unknowns : base3_6588.unknownList = base3_6588_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_6588_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {2} [0, 3]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 3), 1),
    (.pos (.sees 0 3 [4, 11, 13, 14]), 1), (.pos (.sees 0 5 [6, 8, 9, 10, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_6588_leafM : List (List ℕ) :=
  [[], [9], [33], [], [], [], [26640], [5952]]

/-- The masks are those of the entries. -/
theorem base3_6588_leafM_ok : base3_6588_leafM = base3_6588_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_6588_plainE : base3_6588.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_6588_inj : Function.Injective base3_6588.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_6588_ok : Leaf.okPart base3_6588 [] base3_6588_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_6588_chunk0 : Leaf.unkPartM base3_6588_leaf base3_6588_leafM (List.take 32 base3_6588_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_6588_chunk1 : Leaf.unkPartM base3_6588_leaf base3_6588_leafM (List.take 32 (List.drop 32 base3_6588_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_6588_chunk2 : Leaf.unkPartM base3_6588_leaf base3_6588_leafM (List.take 32 (List.drop 64 base3_6588_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_6588_chunk3 : Leaf.unkPartM base3_6588_leaf base3_6588_leafM (List.take 32 (List.drop 96 base3_6588_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_6588_chunk4 : Leaf.unkPartM base3_6588_leaf base3_6588_leafM (List.take 32 (List.drop 128 base3_6588_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_6588_rest : Leaf.restPart base3_6588 base3_6588_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_6588_checked : Leaf.check base3_6588 [] base3_6588_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_6588) (ok := base3_6588_leaf) (chunks := [(List.take 32 base3_6588_U), (List.take 32 (List.drop 32 base3_6588_U)), (List.take 32 (List.drop 64 base3_6588_U)), (List.take 32 (List.drop 96 base3_6588_U)), (List.take 32 (List.drop 128 base3_6588_U))]) base3_6588_ok rfl ?_ base3_6588_leafM_ok ?_ base3_6588_rest
  · rw [base3_6588_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6588_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6588_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6588_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6588_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_6588_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 6589. A private group that is empty is not listed. -/
def base3_6589 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 5}, {2, 3}, {2, 5}, {4, 5}, {1, 2, 3}, {1, 3, 4}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_6589_nz : NeZero base3_6589.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_6589_U : List (Fin base3_6589.n × Fin base3_6589.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (10 : Fin 14))]

theorem base3_6589_unknowns : base3_6589.unknownList = base3_6589_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_6589_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {2} [0, 3]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 3), 1),
    (.pos (.sees 0 3 [4, 9, 12, 13]), 1), (.pos (.sees 0 5 [6, 8, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_6589_leafM : List (List ℕ) :=
  [[], [9], [33], [], [], [], [12816], [3392]]

/-- The masks are those of the entries. -/
theorem base3_6589_leafM_ok : base3_6589_leafM = base3_6589_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_6589_plainE : base3_6589.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_6589_inj : Function.Injective base3_6589.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_6589_ok : Leaf.okPart base3_6589 [] base3_6589_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_6589_chunk0 : Leaf.unkPartM base3_6589_leaf base3_6589_leafM (List.take 32 base3_6589_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_6589_chunk1 : Leaf.unkPartM base3_6589_leaf base3_6589_leafM (List.take 32 (List.drop 32 base3_6589_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_6589_chunk2 : Leaf.unkPartM base3_6589_leaf base3_6589_leafM (List.take 32 (List.drop 64 base3_6589_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_6589_chunk3 : Leaf.unkPartM base3_6589_leaf base3_6589_leafM (List.take 32 (List.drop 96 base3_6589_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_6589_rest : Leaf.restPart base3_6589 base3_6589_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_6589_checked : Leaf.check base3_6589 [] base3_6589_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_6589) (ok := base3_6589_leaf) (chunks := [(List.take 32 base3_6589_U), (List.take 32 (List.drop 32 base3_6589_U)), (List.take 32 (List.drop 64 base3_6589_U)), (List.take 32 (List.drop 96 base3_6589_U))]) base3_6589_ok rfl ?_ base3_6589_leafM_ok ?_ base3_6589_rest
  · rw [base3_6589_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6589_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6589_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6589_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_6589_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 6590. A private group that is empty is not listed. -/
def base3_6590 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 5}, {2, 3}, {3, 5}, {4, 5}, {1, 2, 3}, {1, 3, 4}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_6590_nz : NeZero base3_6590.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_6590_U : List (Fin base3_6590.n × Fin base3_6590.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base3_6590_unknowns : base3_6590.unknownList = base3_6590_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_6590_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.sees 0 2 [3, 7, 9, 12]), 1),
    (.pos (.sees 0 5 [6, 8, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_6590_leafM : List (List ℕ) :=
  [[], [17], [33], [], [], [4744], [3392]]

/-- The masks are those of the entries. -/
theorem base3_6590_leafM_ok : base3_6590_leafM = base3_6590_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_6590_plainE : base3_6590.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_6590_inj : Function.Injective base3_6590.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_6590_ok : Leaf.okPart base3_6590 [] base3_6590_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_6590_chunk0 : Leaf.unkPartM base3_6590_leaf base3_6590_leafM (List.take 32 base3_6590_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_6590_chunk1 : Leaf.unkPartM base3_6590_leaf base3_6590_leafM (List.take 32 (List.drop 32 base3_6590_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_6590_chunk2 : Leaf.unkPartM base3_6590_leaf base3_6590_leafM (List.take 32 (List.drop 64 base3_6590_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_6590_chunk3 : Leaf.unkPartM base3_6590_leaf base3_6590_leafM (List.take 32 (List.drop 96 base3_6590_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_6590_rest : Leaf.restPart base3_6590 base3_6590_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_6590_checked : Leaf.check base3_6590 [] base3_6590_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_6590) (ok := base3_6590_leaf) (chunks := [(List.take 32 base3_6590_U), (List.take 32 (List.drop 32 base3_6590_U)), (List.take 32 (List.drop 64 base3_6590_U)), (List.take 32 (List.drop 96 base3_6590_U))]) base3_6590_ok rfl ?_ base3_6590_leafM_ok ?_ base3_6590_rest
  · rw [base3_6590_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6590_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6590_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6590_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_6590_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 6591. A private group that is empty is not listed. -/
def base3_6591 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 5}, {2, 3}, {4, 5}, {1, 2, 3}, {1, 3, 4}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 3, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_6591_nz : NeZero base3_6591.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_6591_U : List (Fin base3_6591.n × Fin base3_6591.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (6 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (6 : Fin 13)), ((12 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (8 : Fin 13))]

theorem base3_6591_unknowns : base3_6591.unknownList = base3_6591_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_6591_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 1), 1), (.pos (.paircap 5 6), 1),
    (.pos (.paircap 5 8), 1), (.pos (.floor {0, 2} [0, 1, 3, 7]), 1), (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 8, 10]), 1),
    (.pos (.contact 0 2), 1), (.pos (.pair 1 2 (none : Option (Fin 13))), 1), (.pos (.sees 0 3 [4, 9, 11, 12]), 1),
    (.pos (.sees 1 3 [4, 9, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_6591_leafM : List (List ℕ) :=
  [[], [], [], [], [139], [1379], [], [], [6672], [6672]]

/-- The masks are those of the entries. -/
theorem base3_6591_leafM_ok : base3_6591_leafM = base3_6591_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_6591_plainE : base3_6591.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_6591_inj : Function.Injective base3_6591.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_6591_ok : Leaf.okPart base3_6591 [] base3_6591_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_6591_chunk0 : Leaf.unkPartM base3_6591_leaf base3_6591_leafM (List.take 32 base3_6591_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_6591_chunk1 : Leaf.unkPartM base3_6591_leaf base3_6591_leafM (List.take 32 (List.drop 32 base3_6591_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_6591_chunk2 : Leaf.unkPartM base3_6591_leaf base3_6591_leafM (List.take 32 (List.drop 64 base3_6591_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_6591_chunk3 : Leaf.unkPartM base3_6591_leaf base3_6591_leafM (List.take 32 (List.drop 96 base3_6591_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_6591_rest : Leaf.restPart base3_6591 base3_6591_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_6591_checked : Leaf.check base3_6591 [] base3_6591_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_6591) (ok := base3_6591_leaf) (chunks := [(List.take 32 base3_6591_U), (List.take 32 (List.drop 32 base3_6591_U)), (List.take 32 (List.drop 64 base3_6591_U)), (List.take 32 (List.drop 96 base3_6591_U))]) base3_6591_ok rfl ?_ base3_6591_leafM_ok ?_ base3_6591_rest
  · rw [base3_6591_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6591_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6591_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6591_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_6591_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 6592. A private group that is empty is not listed. -/
def base3_6592 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 5}, {2, 4}, {2, 5}, {3, 5}, {4, 5}, {1, 2, 3}, {1, 3, 4}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_6592_nz : NeZero base3_6592.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_6592_U : List (Fin base3_6592.n × Fin base3_6592.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (14 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (14 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (13 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (6 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (12 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (6 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (10 : Fin 15))]

theorem base3_6592_unknowns : base3_6592.unknownList = base3_6592_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_6592_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 3), 2), (.pos (.cap 6), 1),
    (.pos (.cap 10), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {0, 2} [0, 1, 3, 7]), 1),
    (.pos (.floor {2, 4} [0, 3, 5, 9]), 1), (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 7, 8, 10]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 11]), 1),
    (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 9, 10, 12]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 3),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.pair 2 3 (none : Option (Fin 15))), 1), (.pos (.sees 0 3 [4, 11, 13, 14]), 1),
    (.pos (.sees 0 4 [5, 9, 12, 14]), 1), (.pos (.sees 0 5 [6, 8, 10, 11, 12]), 1), (.pos (.sees 3 1 [2, 13, 14]), 1),
    (.pos (.sees 3 3 [4, 11, 13, 14]), 1), (.pos (.sees 6 1 [2, 13, 14]), 1), (.pos (.sees 10 1 [2, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_6592_leafM : List (List ℕ) :=
  [[], [], [], [], [17], [139], [553], [1483], [3161], [5737], [], [], [], [], [26640], [21024], [7488], [24580], [26640], [24580], [24580]]

/-- The masks are those of the entries. -/
theorem base3_6592_leafM_ok : base3_6592_leafM = base3_6592_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_6592_plainE : base3_6592.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_6592_inj : Function.Injective base3_6592.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_6592_ok : Leaf.okPart base3_6592 [] base3_6592_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_6592_chunk0 : Leaf.unkPartM base3_6592_leaf base3_6592_leafM (List.take 32 base3_6592_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_6592_chunk1 : Leaf.unkPartM base3_6592_leaf base3_6592_leafM (List.take 32 (List.drop 32 base3_6592_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_6592_chunk2 : Leaf.unkPartM base3_6592_leaf base3_6592_leafM (List.take 32 (List.drop 64 base3_6592_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_6592_chunk3 : Leaf.unkPartM base3_6592_leaf base3_6592_leafM (List.take 32 (List.drop 96 base3_6592_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_6592_chunk4 : Leaf.unkPartM base3_6592_leaf base3_6592_leafM (List.take 32 (List.drop 128 base3_6592_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_6592_rest : Leaf.restPart base3_6592 base3_6592_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_6592_checked : Leaf.check base3_6592 [] base3_6592_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_6592) (ok := base3_6592_leaf) (chunks := [(List.take 32 base3_6592_U), (List.take 32 (List.drop 32 base3_6592_U)), (List.take 32 (List.drop 64 base3_6592_U)), (List.take 32 (List.drop 96 base3_6592_U)), (List.take 32 (List.drop 128 base3_6592_U))]) base3_6592_ok rfl ?_ base3_6592_leafM_ok ?_ base3_6592_rest
  · rw [base3_6592_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6592_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6592_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6592_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6592_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_6592_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 6593. A private group that is empty is not listed. -/
def base3_6593 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 5}, {2, 4}, {3, 5}, {4, 5}, {1, 2, 3}, {1, 3, 4}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 2, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_6593_nz : NeZero base3_6593.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_6593_U : List (Fin base3_6593.n × Fin base3_6593.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base3_6593_unknowns : base3_6593.unknownList = base3_6593_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_6593_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.sees 0 2 [3, 7, 9, 12]), 1),
    (.pos (.sees 0 5 [6, 8, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_6593_leafM : List (List ℕ) :=
  [[], [17], [33], [], [], [4744], [3392]]

/-- The masks are those of the entries. -/
theorem base3_6593_leafM_ok : base3_6593_leafM = base3_6593_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_6593_plainE : base3_6593.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_6593_inj : Function.Injective base3_6593.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_6593_ok : Leaf.okPart base3_6593 [] base3_6593_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_6593_chunk0 : Leaf.unkPartM base3_6593_leaf base3_6593_leafM (List.take 32 base3_6593_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_6593_chunk1 : Leaf.unkPartM base3_6593_leaf base3_6593_leafM (List.take 32 (List.drop 32 base3_6593_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_6593_chunk2 : Leaf.unkPartM base3_6593_leaf base3_6593_leafM (List.take 32 (List.drop 64 base3_6593_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_6593_chunk3 : Leaf.unkPartM base3_6593_leaf base3_6593_leafM (List.take 32 (List.drop 96 base3_6593_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_6593_rest : Leaf.restPart base3_6593 base3_6593_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_6593_checked : Leaf.check base3_6593 [] base3_6593_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_6593) (ok := base3_6593_leaf) (chunks := [(List.take 32 base3_6593_U), (List.take 32 (List.drop 32 base3_6593_U)), (List.take 32 (List.drop 64 base3_6593_U)), (List.take 32 (List.drop 96 base3_6593_U))]) base3_6593_ok rfl ?_ base3_6593_leafM_ok ?_ base3_6593_rest
  · rw [base3_6593_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6593_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6593_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6593_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_6593_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 6594. A private group that is empty is not listed. -/
def base3_6594 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 5}, {2, 4}, {3, 5}, {4, 5}, {1, 2, 3}, {1, 3, 4}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_6594_nz : NeZero base3_6594.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_6594_U : List (Fin base3_6594.n × Fin base3_6594.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base3_6594_unknowns : base3_6594.unknownList = base3_6594_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_6594_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 5), 1),
    (.pos (.floor {0, 1} [0, 1, 2]), 1), (.pos (.floor {3, 4} [0, 4, 5]), 1), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 7, 9]), 1),
    (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 8, 11]), 1), (.pos (.contact 0 2), 1), (.pos (.sees 0 2 [3, 7, 9, 12]), 1),
    (.pos (.sees 0 3 [4, 10, 12, 13]), 1), (.pos (.sees 0 5 [6, 8, 10, 11]), 1), (.pos (.sees 1 3 [4, 10, 12, 13]), 1),
    (.pos (.sees 5 1 [2, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_6594_leafM : List (List ℕ) :=
  [[], [], [], [7], [49], [683], [2403], [], [4744], [13328], [3392], [13328], [12292]]

/-- The masks are those of the entries. -/
theorem base3_6594_leafM_ok : base3_6594_leafM = base3_6594_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_6594_plainE : base3_6594.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_6594_inj : Function.Injective base3_6594.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_6594_ok : Leaf.okPart base3_6594 [] base3_6594_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_6594_chunk0 : Leaf.unkPartM base3_6594_leaf base3_6594_leafM (List.take 32 base3_6594_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_6594_chunk1 : Leaf.unkPartM base3_6594_leaf base3_6594_leafM (List.take 32 (List.drop 32 base3_6594_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_6594_chunk2 : Leaf.unkPartM base3_6594_leaf base3_6594_leafM (List.take 32 (List.drop 64 base3_6594_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_6594_chunk3 : Leaf.unkPartM base3_6594_leaf base3_6594_leafM (List.take 32 (List.drop 96 base3_6594_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_6594_rest : Leaf.restPart base3_6594 base3_6594_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_6594_checked : Leaf.check base3_6594 [] base3_6594_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_6594) (ok := base3_6594_leaf) (chunks := [(List.take 32 base3_6594_U), (List.take 32 (List.drop 32 base3_6594_U)), (List.take 32 (List.drop 64 base3_6594_U)), (List.take 32 (List.drop 96 base3_6594_U))]) base3_6594_ok rfl ?_ base3_6594_leafM_ok ?_ base3_6594_rest
  · rw [base3_6594_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6594_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6594_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6594_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_6594_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 6595. A private group that is empty is not listed. -/
def base3_6595 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 5}, {2, 5}, {3, 4}, {4, 5}, {1, 2, 3}, {1, 3, 4}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 2, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_6595_nz : NeZero base3_6595.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_6595_U : List (Fin base3_6595.n × Fin base3_6595.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base3_6595_unknowns : base3_6595.unknownList = base3_6595_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_6595_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 1), 1), (.pos (.cap 3), 1),
    (.pos (.cap 5), 1), (.pos (.cap 6), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.floor {0, 1} [0, 1, 2]), 1), (.pos (.floor {0, 2} [0, 1, 3, 7]), 1), (.pos (.floor {0, 4} [0, 1, 5]), 1),
    (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 7, 8, 9]), 1), (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 8, 11]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10]), 1),
    (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 9, 11]), 1), (.pos (.contact 0 2), 3), (.pos (.contact 0 5), 1),
    (.pos (.nosilent 0 7 1 3), 2), (.pos (.pair 2 6 (none : Option (Fin 14))), 1), (.pos (.sees 0 3 [4, 10, 12, 13]), 3),
    (.pos (.sees 0 5 [6, 8, 9, 11]), 2), (.pos (.sees 1 3 [4, 10, 12, 13]), 1), (.pos (.sees 3 1 [2, 12, 13]), 1),
    (.pos (.sees 5 1 [2, 12, 13]), 1), (.pos (.sees 6 3 [4, 10, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_6595_leafM : List (List ℕ) :=
  [[], [], [], [], [], [9], [7], [139], [35], [971], [2403], [1081], [2665], [], [], [], [], [13328], [2880], [13328], [12292], [12292], [13328]]

/-- The masks are those of the entries. -/
theorem base3_6595_leafM_ok : base3_6595_leafM = base3_6595_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_6595_plainE : base3_6595.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_6595_inj : Function.Injective base3_6595.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_6595_ok : Leaf.okPart base3_6595 [] base3_6595_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_6595_chunk0 : Leaf.unkPartM base3_6595_leaf base3_6595_leafM (List.take 32 base3_6595_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_6595_chunk1 : Leaf.unkPartM base3_6595_leaf base3_6595_leafM (List.take 32 (List.drop 32 base3_6595_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_6595_chunk2 : Leaf.unkPartM base3_6595_leaf base3_6595_leafM (List.take 32 (List.drop 64 base3_6595_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_6595_chunk3 : Leaf.unkPartM base3_6595_leaf base3_6595_leafM (List.take 32 (List.drop 96 base3_6595_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_6595_rest : Leaf.restPart base3_6595 base3_6595_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_6595_checked : Leaf.check base3_6595 [] base3_6595_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_6595) (ok := base3_6595_leaf) (chunks := [(List.take 32 base3_6595_U), (List.take 32 (List.drop 32 base3_6595_U)), (List.take 32 (List.drop 64 base3_6595_U)), (List.take 32 (List.drop 96 base3_6595_U))]) base3_6595_ok rfl ?_ base3_6595_leafM_ok ?_ base3_6595_rest
  · rw [base3_6595_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6595_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6595_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6595_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_6595_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 6596. A private group that is empty is not listed. -/
def base3_6596 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 5}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {1, 2, 3}, {1, 3, 4}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_6596_nz : NeZero base3_6596.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_6596_U : List (Fin base3_6596.n × Fin base3_6596.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (14 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (13 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (6 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (12 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (6 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (9 : Fin 15))]

theorem base3_6596_unknowns : base3_6596.unknownList = base3_6596_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_6596_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {2} [0, 3]), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 5), 1),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.sees 0 5 [6, 8, 9, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_6596_leafM : List (List ℕ) :=
  [[], [9], [17], [], [], [], [], [6976]]

/-- The masks are those of the entries. -/
theorem base3_6596_leafM_ok : base3_6596_leafM = base3_6596_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_6596_plainE : base3_6596.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_6596_inj : Function.Injective base3_6596.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_6596_ok : Leaf.okPart base3_6596 [] base3_6596_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_6596_chunk0 : Leaf.unkPartM base3_6596_leaf base3_6596_leafM (List.take 32 base3_6596_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_6596_chunk1 : Leaf.unkPartM base3_6596_leaf base3_6596_leafM (List.take 32 (List.drop 32 base3_6596_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_6596_chunk2 : Leaf.unkPartM base3_6596_leaf base3_6596_leafM (List.take 32 (List.drop 64 base3_6596_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_6596_chunk3 : Leaf.unkPartM base3_6596_leaf base3_6596_leafM (List.take 32 (List.drop 96 base3_6596_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_6596_chunk4 : Leaf.unkPartM base3_6596_leaf base3_6596_leafM (List.take 32 (List.drop 128 base3_6596_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_6596_rest : Leaf.restPart base3_6596 base3_6596_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_6596_checked : Leaf.check base3_6596 [] base3_6596_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_6596) (ok := base3_6596_leaf) (chunks := [(List.take 32 base3_6596_U), (List.take 32 (List.drop 32 base3_6596_U)), (List.take 32 (List.drop 64 base3_6596_U)), (List.take 32 (List.drop 96 base3_6596_U)), (List.take 32 (List.drop 128 base3_6596_U))]) base3_6596_ok rfl ?_ base3_6596_leafM_ok ?_ base3_6596_rest
  · rw [base3_6596_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6596_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6596_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6596_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6596_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_6596_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 6597. A private group that is empty is not listed. -/
def base3_6597 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 5}, {2, 5}, {3, 4}, {4, 5}, {1, 2, 3}, {1, 3, 4}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_6597_nz : NeZero base3_6597.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_6597_U : List (Fin base3_6597.n × Fin base3_6597.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base3_6597_unknowns : base3_6597.unknownList = base3_6597_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_6597_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {2} [0, 3]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 3), 1),
    (.pos (.sees 0 3 [4, 10, 12, 13]), 1), (.pos (.sees 0 5 [6, 8, 9, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_6597_leafM : List (List ℕ) :=
  [[], [9], [33], [], [], [], [13328], [2880]]

/-- The masks are those of the entries. -/
theorem base3_6597_leafM_ok : base3_6597_leafM = base3_6597_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_6597_plainE : base3_6597.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_6597_inj : Function.Injective base3_6597.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_6597_ok : Leaf.okPart base3_6597 [] base3_6597_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_6597_chunk0 : Leaf.unkPartM base3_6597_leaf base3_6597_leafM (List.take 32 base3_6597_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_6597_chunk1 : Leaf.unkPartM base3_6597_leaf base3_6597_leafM (List.take 32 (List.drop 32 base3_6597_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_6597_chunk2 : Leaf.unkPartM base3_6597_leaf base3_6597_leafM (List.take 32 (List.drop 64 base3_6597_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_6597_chunk3 : Leaf.unkPartM base3_6597_leaf base3_6597_leafM (List.take 32 (List.drop 96 base3_6597_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_6597_rest : Leaf.restPart base3_6597 base3_6597_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_6597_checked : Leaf.check base3_6597 [] base3_6597_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_6597) (ok := base3_6597_leaf) (chunks := [(List.take 32 base3_6597_U), (List.take 32 (List.drop 32 base3_6597_U)), (List.take 32 (List.drop 64 base3_6597_U)), (List.take 32 (List.drop 96 base3_6597_U))]) base3_6597_ok rfl ?_ base3_6597_leafM_ok ?_ base3_6597_rest
  · rw [base3_6597_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6597_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6597_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6597_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_6597_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 6598. A private group that is empty is not listed. -/
def base3_6598 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 5}, {2, 5}, {3, 5}, {4, 5}, {1, 2, 3}, {1, 3, 4}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_6598_nz : NeZero base3_6598.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_6598_U : List (Fin base3_6598.n × Fin base3_6598.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base3_6598_unknowns : base3_6598.unknownList = base3_6598_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_6598_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 9), (.pos (.cap 1), 3), (.pos (.cap 3), 2),
    (.pos (.cap 4), 1), (.pos (.cap 5), 1), (.pos (.cap 6), 6),
    (.pos (.cap 8), 2), (.pos (.cap 9), 1), (.pos (.floor {0, 1} [0, 1, 2]), 1),
    (.pos (.floor {0, 2} [0, 1, 3, 7]), 1), (.pos (.floor {4, 5} [0, 5, 6, 11]), 1), (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 7, 8, 9]), 4),
    (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 8, 10]), 2), (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 8, 11]), 3), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 9, 10]), 2),
    (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 9, 11]), 2), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 10, 11]), 1), (.pos (.floor {1, 2, 3, 4} [0, 2, 3, 4, 5, 12, 13]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 7), (.pos (.nosilent 0 7 1 3), 3),
    (.pos (.pair 1 5 (none : Option (Fin 14))), 1), (.pos (.pair 4 6 (some 10 : Option (Fin 14))), 2), (.pos (.sees 0 2 [3, 7, 9, 12]), 1),
    (.pos (.sees 0 3 [4, 10, 12, 13]), 4), (.pos (.sees 0 4 [5, 11, 13]), 2), (.pos (.sees 1 1 [2, 12, 13]), 2),
    (.pos (.sees 1 3 [4, 10, 12, 13]), 1), (.pos (.sees 3 1 [2, 12, 13]), 1), (.pos (.sees 4 0 [1, 7, 8]), 1),
    (.pos (.sees 6 1 [2, 12, 13]), 6), (.pos (.sees 8 1 [2, 12, 13]), 2), (.pos (.sees 9 1 [2, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_6598_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [7], [139], [2145], [971], [1363], [2403], [1625], [2665], [3185], [12349], [], [], [], [], [], [4744], [13328], [10272], [12292], [13328], [12292], [386], [12292], [12292], [12292]]

/-- The masks are those of the entries. -/
theorem base3_6598_leafM_ok : base3_6598_leafM = base3_6598_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_6598_plainE : base3_6598.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_6598_inj : Function.Injective base3_6598.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_6598_ok : Leaf.okPart base3_6598 [] base3_6598_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_6598_chunk0 : Leaf.unkPartM base3_6598_leaf base3_6598_leafM (List.take 32 base3_6598_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_6598_chunk1 : Leaf.unkPartM base3_6598_leaf base3_6598_leafM (List.take 32 (List.drop 32 base3_6598_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_6598_chunk2 : Leaf.unkPartM base3_6598_leaf base3_6598_leafM (List.take 32 (List.drop 64 base3_6598_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_6598_chunk3 : Leaf.unkPartM base3_6598_leaf base3_6598_leafM (List.take 32 (List.drop 96 base3_6598_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_6598_rest : Leaf.restPart base3_6598 base3_6598_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_6598_checked : Leaf.check base3_6598 [] base3_6598_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_6598) (ok := base3_6598_leaf) (chunks := [(List.take 32 base3_6598_U), (List.take 32 (List.drop 32 base3_6598_U)), (List.take 32 (List.drop 64 base3_6598_U)), (List.take 32 (List.drop 96 base3_6598_U))]) base3_6598_ok rfl ?_ base3_6598_leafM_ok ?_ base3_6598_rest
  · rw [base3_6598_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6598_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6598_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6598_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_6598_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 6599. A private group that is empty is not listed. -/
def base3_6599 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 5}, {1, 5}, {2, 3}, {3, 4}, {4, 5}, {0, 2, 3}, {0, 2, 4}],
   [7, 4, 4, 3, 3, 3, 2, 1, 2, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_6599_nz : NeZero base3_6599.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_6599_U : List (Fin base3_6599.n × Fin base3_6599.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base3_6599_unknowns : base3_6599.unknownList = base3_6599_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_6599_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.sees 0 2 [3, 9, 12, 13]), 1),
    (.pos (.sees 0 5 [6, 7, 8, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_6599_leafM : List (List ℕ) :=
  [[], [17], [33], [], [], [12808], [2496]]

/-- The masks are those of the entries. -/
theorem base3_6599_leafM_ok : base3_6599_leafM = base3_6599_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_6599_plainE : base3_6599.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_6599_inj : Function.Injective base3_6599.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_6599_ok : Leaf.okPart base3_6599 [] base3_6599_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_6599_chunk0 : Leaf.unkPartM base3_6599_leaf base3_6599_leafM (List.take 32 base3_6599_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_6599_chunk1 : Leaf.unkPartM base3_6599_leaf base3_6599_leafM (List.take 32 (List.drop 32 base3_6599_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_6599_chunk2 : Leaf.unkPartM base3_6599_leaf base3_6599_leafM (List.take 32 (List.drop 64 base3_6599_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_6599_chunk3 : Leaf.unkPartM base3_6599_leaf base3_6599_leafM (List.take 32 (List.drop 96 base3_6599_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_6599_rest : Leaf.restPart base3_6599 base3_6599_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_6599_checked : Leaf.check base3_6599 [] base3_6599_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_6599) (ok := base3_6599_leaf) (chunks := [(List.take 32 base3_6599_U), (List.take 32 (List.drop 32 base3_6599_U)), (List.take 32 (List.drop 64 base3_6599_U)), (List.take 32 (List.drop 96 base3_6599_U))]) base3_6599_ok rfl ?_ base3_6599_leafM_ok ?_ base3_6599_rest
  · rw [base3_6599_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6599_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6599_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6599_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_6599_chunk3

end Erdos151
